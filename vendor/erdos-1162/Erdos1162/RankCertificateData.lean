module

public import Erdos1162.RankCertificate

/-!
# Rank certificate rows for the binary-tree group of degree eight

The rows `rankRow0` through `rankRow202` record ambient and normal subgroup masks together with
words in square and commutator defects. The corresponding theorems `rankRow0_checked` through
`rankRow202_checked` verify each row by kernel decision, providing rank witnesses for normal
sections matching the recorded masks.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def rankRow0 : RankRow := ⟨1370928719139380612372800598765471745, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩

theorem rankRow0_checked : rankRow0.checked := by
  decide +kernel

def rankRow1 : RankRow := ⟨1371101031726976075570015147876419585, 1371101031726976075570015147876419585, [[], [.square ⟨11⟩]]⟩

theorem rankRow1_checked : rankRow1.checked := by
  decide +kernel

def rankRow2 : RankRow := ⟨1412477155984005239706082888122896385, 1412477155984005239706082888122896385, [[], [.square ⟨19⟩]]⟩

theorem rankRow2_checked : rankRow2.checked := by
  decide +kernel

def rankRow3 : RankRow := ⟨1412953942478099920762061462425309185, 1412953942478099920762061462425309185, [[], [.square ⟨21⟩]]⟩

theorem rankRow3_checked : rankRow3.checked := by
  decide +kernel

def rankRow4 : RankRow := ⟨1495706174898938701301939868760285185, 1495706174898938701301939868760285185, [[], [.square ⟨13⟩]]⟩

theorem rankRow4_checked : rankRow4.checked := by
  decide +kernel

def rankRow5 : RankRow := ⟨1496030614147063435384185466285727745, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩

theorem rankRow5_checked : rankRow5.checked := by
  decide +kernel

def rankRow6 : RankRow := ⟨3987684225272255613289408036708810755, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩

theorem rankRow6_checked : rankRow6.checked := by
  decide +kernel

def rankRow7 : RankRow := ⟨3987699199166483829341840497969201155, 3987699199166483829341840497969201155, [[], [.square ⟨31⟩]]⟩

theorem rankRow7_checked : rankRow7.checked := by
  decide +kernel

def rankRow8 : RankRow := ⟨3987699199394078281930752086142615555, 3987699199394078281930752086142615555, [[], [.square ⟨31⟩]]⟩

theorem rankRow8_checked : rankRow8.checked := by
  decide +kernel

def rankRow9 : RankRow := ⟨3988657543016629815536144829285138435, 3988657543016629815536144829285138435, [[], [.square ⟨21⟩]]⟩

theorem rankRow9_checked : rankRow9.checked := by
  decide +kernel

def rankRow10 : RankRow := ⟨4050235191345198725203904916502612995, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩

theorem rankRow10_checked : rankRow10.checked := by
  decide +kernel

def rankRow11 : RankRow := ⟨4050235191345198725203904916502612995, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩

theorem rankRow11_checked : rankRow11.checked := by
  decide +kernel

def rankRow12 : RankRow := ⟨4050235191345198725203904916502612995, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩

theorem rankRow12_checked : rankRow12.checked := by
  decide +kernel

def rankRow13 : RankRow := ⟨4050235191345198725203904916502612995, 4050235191345198725203904916502612995, [[], [.square ⟨10⟩], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨10⟩]]⟩

theorem rankRow13_checked : rankRow13.checked := by
  decide +kernel

def rankRow14 : RankRow := ⟨4236914240279146157155780048290066435, 4236914240279146157155780048290066435, [[], [.square ⟨13⟩]]⟩

theorem rankRow14_checked : rankRow14.checked := by
  decide +kernel

def rankRow15 : RankRow := ⟨4237888033856722959720982217782996995, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩

theorem rankRow15_checked : rankRow15.checked := by
  decide +kernel

def rankRow16 : RankRow := ⟨4237888033856722959720982217782996995, 1412953942478099920762061462425309185, [[], [.square ⟨21⟩]]⟩

theorem rankRow16_checked : rankRow16.checked := by
  decide +kernel

def rankRow17 : RankRow := ⟨4237888033856722959720982217782996995, 1495706174898938701301939868760285185, [[], [.square ⟨13⟩]]⟩

theorem rankRow17_checked : rankRow17.checked := by
  decide +kernel

def rankRow18 : RankRow := ⟨4237888033856722959720982217782996995, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩

theorem rankRow18_checked : rankRow18.checked := by
  decide +kernel

def rankRow19 : RankRow := ⟨4237888033856722959720982217782996995, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩

theorem rankRow19_checked : rankRow19.checked := by
  decide +kernel

def rankRow20 : RankRow := ⟨4237888033856722959720982217782996995, 3988657543016629815536144829285138435, [[], [.square ⟨21⟩]]⟩

theorem rankRow20_checked : rankRow20.checked := by
  decide +kernel

def rankRow21 : RankRow := ⟨4237888033856722959720982217782996995, 4236914240279146157155780048290066435, [[], [.square ⟨13⟩]]⟩

theorem rankRow21_checked : rankRow21.checked := by
  decide +kernel

def rankRow22 : RankRow := ⟨4237888033856722959720982217782996995, 4237888033856722959720982217782996995, [[], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨13⟩]]⟩

theorem rankRow22_checked : rankRow22.checked := by
  decide +kernel

def rankRow23 : RankRow := ⟨4988499503946589572771001576225554435, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩

theorem rankRow23_checked : rankRow23.checked := by
  decide +kernel

def rankRow24 : RankRow := ⟨4988499503946589572771001576225554435, 1996438260950101013159476323667705857, [[], [.square ⟨15⟩]]⟩

theorem rankRow24_checked : rankRow24.checked := by
  decide +kernel

def rankRow25 : RankRow := ⟨4988499503946589572771001576225554435, 3987684225042876106063574181447991299, [[], [.square ⟨25⟩]]⟩

theorem rankRow25_checked : rankRow25.checked := by
  decide +kernel

def rankRow26 : RankRow := ⟨4988499503946589572771001576225554435, 4988499503946589572771001576225554435, [[], [.square ⟨14⟩], [.square ⟨15⟩], [.square ⟨23⟩]]⟩

theorem rankRow26_checked : rankRow26.checked := by
  decide +kernel

def rankRow27 : RankRow := ⟨6646146317219326225412928430176993285, 6646146317219326225412928430176993285, [[], [.square ⟨45⟩]]⟩

theorem rankRow27_checked : rankRow27.checked := by
  decide +kernel

def rankRow28 : RankRow := ⟨6646146317342154977603769604746772485, 6646146317342154977603769604746772485, [[], [.square ⟨43⟩]]⟩

theorem rankRow28_checked : rankRow28.checked := by
  decide +kernel

def rankRow29 : RankRow := ⟨22596881315871465646218128813266567185, 22596881315871465646218128813266567185, [[], [.square ⟨43⟩]]⟩

theorem rankRow29_checked : rankRow29.checked := by
  decide +kernel

def rankRow30 : RankRow := ⟨22596881316052096164145836422928007185, 22596881316052096164145836422928007185, [[], [.square ⟨45⟩]]⟩

theorem rankRow30_checked : rankRow30.checked := by
  decide +kernel

def rankRow31 : RankRow := ⟨86399824875898641093384605432000020545, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩

theorem rankRow31_checked : rankRow31.checked := by
  decide +kernel

def rankRow32 : RankRow := ⟨86399824876007869430158812029743267905, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩

theorem rankRow32_checked : rankRow32.checked := by
  decide +kernel

def rankRow33 : RankRow := ⟨86399830025759852679065733246578851905, 86399830025759852679065733246578851905, [[], [.square ⟨25⟩]]⟩

theorem rankRow33_checked : rankRow33.checked := by
  decide +kernel

def rankRow34 : RankRow := ⟨86399830025838125903501073210765475905, 86399830025838125903501073210765475905, [[], [.square ⟨25⟩]]⟩

theorem rankRow34_checked : rankRow34.checked := by
  decide +kernel

def rankRow35 : RankRow := ⟨86608328059033922603608154638618470465, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩

theorem rankRow35_checked : rankRow35.checked := by
  decide +kernel

def rankRow36 : RankRow := ⟨86608328059033922603608154638618470465, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩

theorem rankRow36_checked : rankRow36.checked := by
  decide +kernel

def rankRow37 : RankRow := ⟨86608328059033922603608154638618470465, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow37_checked : rankRow37.checked := by
  decide +kernel

def rankRow38 : RankRow := ⟨86608328059033922603608154638618470465, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨11⟩]]⟩

theorem rankRow38_checked : rankRow38.checked := by
  decide +kernel

def rankRow39 : RankRow := ⟨87077460221020038291127261229920453185, 1339653234169539050632727095844930049, [[], [.square ⟨9⟩]]⟩

theorem rankRow39_checked : rankRow39.checked := by
  decide +kernel

def rankRow40 : RankRow := ⟨87077460221020038291127261229920453185, 1996438260950101013159476323667705857, [[], [.square ⟨15⟩]]⟩

theorem rankRow40_checked : rankRow40.checked := by
  decide +kernel

def rankRow41 : RankRow := ⟨87077460221020038291127261229920453185, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow41_checked : rankRow41.checked := by
  decide +kernel

def rankRow42 : RankRow := ⟨87077460221020038291127261229920453185, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩

theorem rankRow42_checked : rankRow42.checked := by
  decide +kernel

def rankRow43 : RankRow := ⟨112984386376317983100976908038895042645, 6646146317219326225412928430176993285, [[], [.square ⟨45⟩]]⟩

theorem rankRow43_checked : rankRow43.checked := by
  decide +kernel

def rankRow44 : RankRow := ⟨112984386376317983100976908038895042645, 6646146317342154977603769604746772485, [[], [.square ⟨43⟩]]⟩

theorem rankRow44_checked : rankRow44.checked := by
  decide +kernel

def rankRow45 : RankRow := ⟨112984386376317983100976908038895042645, 22596881315871465646218128813266567185, [[], [.square ⟨43⟩]]⟩

theorem rankRow45_checked : rankRow45.checked := by
  decide +kernel

def rankRow46 : RankRow := ⟨112984386376317983100976908038895042645, 22596881316052096164145836422928007185, [[], [.square ⟨45⟩]]⟩

theorem rankRow46_checked : rankRow46.checked := by
  decide +kernel

def rankRow47 : RankRow := ⟨112984386376317983100976908038895042645, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩

theorem rankRow47_checked : rankRow47.checked := by
  decide +kernel

def rankRow48 : RankRow := ⟨112984386376317983100976908038895042645, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩

theorem rankRow48_checked : rankRow48.checked := by
  decide +kernel

def rankRow49 : RankRow := ⟨112984386376317983100976908038895042645, 112984386376111662909292295576491130965, [[], [.comm ⟨41⟩ ⟨2⟩]]⟩

theorem rankRow49_checked : rankRow49.checked := by
  decide +kernel

def rankRow50 : RankRow := ⟨112984386376317983100976908038895042645, 112984386376317983100976908038895042645, [[], [.square ⟨43⟩], [.square ⟨45⟩], [.square ⟨45⟩, .square ⟨43⟩]]⟩

theorem rankRow50_checked : rankRow50.checked := by
  decide +kernel

def rankRow51 : RankRow := ⟨112984393110505476621760991029152972885, 112984393110505476621760991029152972885, [[], [.square ⟨25⟩]]⟩

theorem rankRow51_checked : rankRow51.checked := by
  decide +kernel

def rankRow52 : RankRow := ⟨113870524904410819303781803146819054165, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩

theorem rankRow52_checked : rankRow52.checked := by
  decide +kernel

def rankRow53 : RankRow := ⟨113870524904410819303781803146819054165, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow53_checked : rankRow53.checked := by
  decide +kernel

def rankRow54 : RankRow := ⟨113870524904410819303781803146819054165, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨2⟩ ⟨11⟩]]⟩

theorem rankRow54_checked : rankRow54.checked := by
  decide +kernel

def rankRow55 : RankRow := ⟨113870524904410819303781803146819054165, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩

theorem rankRow55_checked : rankRow55.checked := by
  decide +kernel

def rankRow56 : RankRow := ⟨113870524904410819303781803146819054165, 112984386376111662909292295576491130965, [[], [.comm ⟨9⟩ ⟨2⟩]]⟩

theorem rankRow56_checked : rankRow56.checked := by
  decide +kernel

def rankRow57 : RankRow := ⟨113870524904410819303781803146819054165, 112984386376214823005134601807693086805, [[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨9⟩ ⟨2⟩]]⟩

theorem rankRow57_checked : rankRow57.checked := by
  decide +kernel

def rankRow58 : RankRow := ⟨113870524904410819303781803146819054165, 113870524904410819303781803146819054165, [[], [.square ⟨9⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨9⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨9⟩]]⟩

theorem rankRow58_checked : rankRow58.checked := by
  decide +kernel

def rankRow59 : RankRow := ⟨139568947876373230652655188653312573545, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩

theorem rankRow59_checked : rankRow59.checked := by
  decide +kernel

def rankRow60 : RankRow := ⟨139568947876500663712225096350679695465, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩

theorem rankRow60_checked : rankRow60.checked := by
  decide +kernel

def rankRow61 : RankRow := ⟨139568947876500663712225096350679695465, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow61_checked : rankRow61.checked := by
  decide +kernel

def rankRow62 : RankRow := ⟨139568947876500663712225096350679695465, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩

theorem rankRow62_checked : rankRow62.checked := by
  decide +kernel

def rankRow63 : RankRow := ⟨139568947876500663712225096350679695465, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩

theorem rankRow63_checked : rankRow63.checked := by
  decide +kernel

def rankRow64 : RankRow := ⟨139568947876555277880612199649551319145, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩

theorem rankRow64_checked : rankRow64.checked := by
  decide +kernel

def rankRow65 : RankRow := ⟨139568947876555277880612199649551319145, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩

theorem rankRow65_checked : rankRow65.checked := by
  decide +kernel

def rankRow66 : RankRow := ⟨139568947876555277880612199649551319145, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩

theorem rankRow66_checked : rankRow66.checked := by
  decide +kernel

def rankRow67 : RankRow := ⟨139568947876555277880612199649551319145, 139568947876555277880612199649551319145, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨42⟩]]⟩

theorem rankRow67_checked : rankRow67.checked := by
  decide +kernel

def rankRow68 : RankRow := ⟨139568951441640543794550380363545313385, 139568951441640543794550380363545313385, [[], [.square ⟨3⟩]]⟩

theorem rankRow68_checked : rankRow68.checked := by
  decide +kernel

def rankRow69 : RankRow := ⟨140116268732151132014330720707198675305, 1334440654591915542993625911497130241, [[], [.comm ⟨3⟩ ⟨8⟩]]⟩

theorem rankRow69_checked : rankRow69.checked := by
  decide +kernel

def rankRow70 : RankRow := ⟨140116268732151132014330720707198675305, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩

theorem rankRow70_checked : rankRow70.checked := by
  decide +kernel

def rankRow71 : RankRow := ⟨140116268732151132014330720707198675305, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow71_checked : rankRow71.checked := by
  decide +kernel

def rankRow72 : RankRow := ⟨140116268732151132014330720707198675305, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨3⟩ ⟨11⟩]]⟩

theorem rankRow72_checked : rankRow72.checked := by
  decide +kernel

def rankRow73 : RankRow := ⟨140116268732151132014330720707198675305, 86738642548474510294585684247313465665, [[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨3⟩ ⟨8⟩]]⟩

theorem rankRow73_checked : rankRow73.checked := by
  decide +kernel

def rankRow74 : RankRow := ⟨140116268732151132014330720707198675305, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩

theorem rankRow74_checked : rankRow74.checked := by
  decide +kernel

def rankRow75 : RankRow := ⟨140116268732151132014330720707198675305, 140116268732151132014330720707198675305, [[], [.square ⟨3⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨3⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨3⟩]]⟩

theorem rankRow75_checked : rankRow75.checked := by
  decide +kernel

def rankRow76 : RankRow := ⟨140350834813144189858090274002849666665, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩

theorem rankRow76_checked : rankRow76.checked := by
  decide +kernel

def rankRow77 : RankRow := ⟨140350834813144189858090274002849666665, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩

theorem rankRow77_checked : rankRow77.checked := by
  decide +kernel

def rankRow78 : RankRow := ⟨140350834813144189858090274002849666665, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow78_checked : rankRow78.checked := by
  decide +kernel

def rankRow79 : RankRow := ⟨140350834813144189858090274002849666665, 86504076467481452450826130951662474305, [[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨3⟩ ⟨10⟩]]⟩

theorem rankRow79_checked : rankRow79.checked := by
  decide +kernel

def rankRow80 : RankRow := ⟨140350834813144189858090274002849666665, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩

theorem rankRow80_checked : rankRow80.checked := by
  decide +kernel

def rankRow81 : RankRow := ⟨140350834813144189858090274002849666665, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩

theorem rankRow81_checked : rankRow81.checked := by
  decide +kernel

def rankRow82 : RankRow := ⟨140350834813144189858090274002849666665, 140350834813144189858090274002849666665, [[], [.square ⟨3⟩], [.square ⟨9⟩], [.square ⟨10⟩], [.square ⟨10⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩]]⟩

theorem rankRow82_checked : rankRow82.checked := by
  decide +kernel

def rankRow83 : RankRow := ⟨171470416685393271835444630500698751105, 171470416685393271835444630500698751105, [[], [.square ⟨25⟩]]⟩

theorem rankRow83_checked : rankRow83.checked := by
  decide +kernel

def rankRow84 : RankRow := ⟨171470416685469136652974267696756555905, 171470416685469136652974267696756555905, [[], [.square ⟨25⟩]]⟩

theorem rankRow84_checked : rankRow84.checked := by
  decide +kernel

def rankRow85 : RankRow := ⟨171470421676767212724991745183843352705, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩

theorem rankRow85_checked : rankRow85.checked := by
  decide +kernel

def rankRow86 : RankRow := ⟨171470898245305884702344346232205869185, 171470898245305884702344346232205869185, [[], [.square ⟨19⟩]]⟩

theorem rankRow86_checked : rankRow86.checked := by
  decide +kernel

def rankRow87 : RankRow := ⟨171595026580938773238447340820273043585, 171595026580938773238447340820273043585, [[], [.square ⟨11⟩]]⟩

theorem rankRow87_checked : rankRow87.checked := by
  decide +kernel

def rankRow88 : RankRow := ⟨171595523590343997248411934497397282945, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩

theorem rankRow88_checked : rankRow88.checked := by
  decide +kernel

def rankRow89 : RankRow := ⟨171595523590343997248411934497397282945, 1371101031726976075570015147876419585, [[], [.square ⟨11⟩]]⟩

theorem rankRow89_checked : rankRow89.checked := by
  decide +kernel

def rankRow90 : RankRow := ⟨171595523590343997248411934497397282945, 1412477155984005239706082888122896385, [[], [.square ⟨19⟩]]⟩

theorem rankRow90_checked : rankRow90.checked := by
  decide +kernel

def rankRow91 : RankRow := ⟨171595523590343997248411934497397282945, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩

theorem rankRow91_checked : rankRow91.checked := by
  decide +kernel

def rankRow92 : RankRow := ⟨171595523590343997248411934497397282945, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩

theorem rankRow92_checked : rankRow92.checked := by
  decide +kernel

def rankRow93 : RankRow := ⟨171595523590343997248411934497397282945, 171470898245305884702344346232205869185, [[], [.square ⟨19⟩]]⟩

theorem rankRow93_checked : rankRow93.checked := by
  decide +kernel

def rankRow94 : RankRow := ⟨171595523590343997248411934497397282945, 171595026580938773238447340820273043585, [[], [.square ⟨11⟩]]⟩

theorem rankRow94_checked : rankRow94.checked := by
  decide +kernel

def rankRow95 : RankRow := ⟨171595523590343997248411934497397282945, 171595523590343997248411934497397282945, [[], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩]]⟩

theorem rankRow95_checked : rankRow95.checked := by
  decide +kernel

def rankRow96 : RankRow := ⟨171658074537847838659917626931157410945, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩

theorem rankRow96_checked : rankRow96.checked := by
  decide +kernel

def rankRow97 : RankRow := ⟨171658074537847838659917626931157410945, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩

theorem rankRow97_checked : rankRow97.checked := by
  decide +kernel

def rankRow98 : RankRow := ⟨171658074537847838659917626931157410945, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩

theorem rankRow98_checked : rankRow98.checked := by
  decide +kernel

def rankRow99 : RankRow := ⟨171658074537847838659917626931157410945, 171658074537847838659917626931157410945, [[], [.square ⟨10⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨10⟩]]⟩

theorem rankRow99_checked : rankRow99.checked := by
  decide +kernel

def rankRow100 : RankRow := ⟨171814451928966824064914367969218413185, 1339653234169539050632727095844930049, [[], [.square ⟨9⟩]]⟩

theorem rankRow100_checked : rankRow100.checked := by
  decide +kernel

def rankRow101 : RankRow := ⟨171814451928966824064914367969218413185, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩

theorem rankRow101_checked : rankRow101.checked := by
  decide +kernel

def rankRow102 : RankRow := ⟨171814451928966824064914367969218413185, 171470421676843672560733689802263625857, [[], [.square ⟨31⟩]]⟩

theorem rankRow102_checked : rankRow102.checked := by
  decide +kernel

def rankRow103 : RankRow := ⟨171814451928966824064914367969218413185, 171814451928966824064914367969218413185, [[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨17⟩]]⟩

theorem rankRow103_checked : rankRow103.checked := by
  decide +kernel

def rankRow104 : RankRow := ⟨259199459178059516077761423955942441155, 259199459178059516077761423955942441155, [[], [.square ⟨49⟩]]⟩

theorem rankRow104_checked : rankRow104.checked := by
  decide +kernel

def rankRow105 : RankRow := ⟨259199459178294335751067443848502313155, 259199459178294335751067443848502313155, [[], [.square ⟨46⟩]]⟩

theorem rankRow105_checked : rankRow105.checked := by
  decide +kernel

def rankRow106 : RankRow := ⟨259199463931748346072102632368310845635, 259199463931748346072102632368310845635, [[], [.square ⟨27⟩]]⟩

theorem rankRow106_checked : rankRow106.checked := by
  decide +kernel

def rankRow107 : RankRow := ⟨259199474627550285497788207499009065155, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩

theorem rankRow107_checked : rankRow107.checked := by
  decide +kernel

def rankRow108 : RankRow := ⟨259199474627623104388971011897504563395, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩

theorem rankRow108_checked : rankRow108.checked := by
  decide +kernel

def rankRow109 : RankRow := ⟨259199474627623104388971011897504563395, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩

theorem rankRow109_checked : rankRow109.checked := by
  decide +kernel

def rankRow110 : RankRow := ⟨259199474627623104388971011897504563395, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩

theorem rankRow110_checked : rankRow110.checked := by
  decide +kernel

def rankRow111 : RankRow := ⟨259199474627623104388971011897504563395, 259199474627623104388971011897504563395, [[], [.square ⟨25⟩], [.square ⟨42⟩], [.square ⟨43⟩]]⟩

theorem rankRow111_checked : rankRow111.checked := by
  decide +kernel

def rankRow112 : RankRow := ⟨259199474627786946894132321794119434435, 3987684225042876106063574181447991299, [[], [.square ⟨25⟩]]⟩

theorem rankRow112_checked : rankRow112.checked := by
  decide +kernel

def rankRow113 : RankRow := ⟨259199474627786946894132321794119434435, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩

theorem rankRow113_checked : rankRow113.checked := by
  decide +kernel

def rankRow114 : RankRow := ⟨259199474627786946894132321794119434435, 3987699199166483829341840497969201155, [[], [.square ⟨31⟩]]⟩

theorem rankRow114_checked : rankRow114.checked := by
  decide +kernel

def rankRow115 : RankRow := ⟨259199474627786946894132321794119434435, 3987699199394078281930752086142615555, [[], [.square ⟨31⟩]]⟩

theorem rankRow115_checked : rankRow115.checked := by
  decide +kernel

def rankRow116 : RankRow := ⟨259199474627786946894132321794119434435, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow116_checked : rankRow116.checked := by
  decide +kernel

def rankRow117 : RankRow := ⟨259199474627786946894132321794119434435, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩

theorem rankRow117_checked : rankRow117.checked := by
  decide +kernel

def rankRow118 : RankRow := ⟨259199474627786946894132321794119434435, 86399830025759852679065733246578851905, [[], [.square ⟨25⟩]]⟩

theorem rankRow118_checked : rankRow118.checked := by
  decide +kernel

def rankRow119 : RankRow := ⟨259199474627786946894132321794119434435, 86399830025838125903501073210765475905, [[], [.square ⟨25⟩]]⟩

theorem rankRow119_checked : rankRow119.checked := by
  decide +kernel

def rankRow120 : RankRow := ⟨259199474627786946894132321794119434435, 171470416685393271835444630500698751105, [[], [.square ⟨25⟩]]⟩

theorem rankRow120_checked : rankRow120.checked := by
  decide +kernel

def rankRow121 : RankRow := ⟨259199474627786946894132321794119434435, 171470416685469136652974267696756555905, [[], [.square ⟨25⟩]]⟩

theorem rankRow121_checked : rankRow121.checked := by
  decide +kernel

def rankRow122 : RankRow := ⟨259199474627786946894132321794119434435, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩

theorem rankRow122_checked : rankRow122.checked := by
  decide +kernel

def rankRow123 : RankRow := ⟨259199474627786946894132321794119434435, 171470421676843672560733689802263625857, [[], [.square ⟨31⟩]]⟩

theorem rankRow123_checked : rankRow123.checked := by
  decide +kernel

def rankRow124 : RankRow := ⟨259199474627786946894132321794119434435, 259199459178059516077761423955942441155, [[], [.square ⟨49⟩]]⟩

theorem rankRow124_checked : rankRow124.checked := by
  decide +kernel

def rankRow125 : RankRow := ⟨259199474627786946894132321794119434435, 259199459178294335751067443848502313155, [[], [.square ⟨46⟩]]⟩

theorem rankRow125_checked : rankRow125.checked := by
  decide +kernel

def rankRow126 : RankRow := ⟨259199474627786946894132321794119434435, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩

theorem rankRow126_checked : rankRow126.checked := by
  decide +kernel

def rankRow127 : RankRow := ⟨259512229402444357352478392854987422915, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩

theorem rankRow127_checked : rankRow127.checked := by
  decide +kernel

def rankRow128 : RankRow := ⟨259512229402444357352478392854987422915, 1370928719139380612372800598765471745, [[], [.square ⟨11⟩]]⟩

theorem rankRow128_checked : rankRow128.checked := by
  decide +kernel

def rankRow129 : RankRow := ⟨259512229402444357352478392854987422915, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩

theorem rankRow129_checked : rankRow129.checked := by
  decide +kernel

def rankRow130 : RankRow := ⟨259512229402444357352478392854987422915, 1496030614147063435384185466285727745, [[], [.square ⟨13⟩]]⟩

theorem rankRow130_checked : rankRow130.checked := by
  decide +kernel

def rankRow131 : RankRow := ⟨259512229402444357352478392854987422915, 3987684225272255613289408036708810755, [[], [.square ⟨25⟩]]⟩

theorem rankRow131_checked : rankRow131.checked := by
  decide +kernel

def rankRow132 : RankRow := ⟨259512229402444357352478392854987422915, 4050235191345198725203904916502612995, [[], [.square ⟨10⟩], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨10⟩]]⟩

theorem rankRow132_checked : rankRow132.checked := by
  decide +kernel

def rankRow133 : RankRow := ⟨259512229402444357352478392854987422915, 4237888033856722959720982217782996995, [[], [.square ⟨13⟩], [.comm ⟨6⟩ ⟨12⟩], [.comm ⟨6⟩ ⟨12⟩, .square ⟨13⟩]]⟩

theorem rankRow133_checked : rankRow133.checked := by
  decide +kernel

def rankRow134 : RankRow := ⟨259512229402444357352478392854987422915, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow134_checked : rankRow134.checked := by
  decide +kernel

def rankRow135 : RankRow := ⟨259512229402444357352478392854987422915, 86504076467481452450826130951662474305, [[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩]]⟩

theorem rankRow135_checked : rankRow135.checked := by
  decide +kernel

def rankRow136 : RankRow := ⟨259512229402444357352478392854987422915, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨11⟩]]⟩

theorem rankRow136_checked : rankRow136.checked := by
  decide +kernel

def rankRow137 : RankRow := ⟨259512229402444357352478392854987422915, 171470421676767212724991745183843352705, [[], [.square ⟨31⟩]]⟩

theorem rankRow137_checked : rankRow137.checked := by
  decide +kernel

def rankRow138 : RankRow := ⟨259512229402444357352478392854987422915, 171595523590343997248411934497397282945, [[], [.square ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩], [.comm ⟨1⟩ ⟨11⟩, .square ⟨11⟩]]⟩

theorem rankRow138_checked : rankRow138.checked := by
  decide +kernel

def rankRow139 : RankRow := ⟨259512229402444357352478392854987422915, 171658074537847838659917626931157410945, [[], [.square ⟨10⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨10⟩]]⟩

theorem rankRow139_checked : rankRow139.checked := by
  decide +kernel

def rankRow140 : RankRow := ⟨259512229402444357352478392854987422915, 259199474627786946894132321794119434435, [[], [.square ⟨25⟩], [.comm ⟨10⟩ ⟨1⟩], [.comm ⟨10⟩ ⟨6⟩]]⟩

theorem rankRow140_checked : rankRow140.checked := by
  decide +kernel

def rankRow141 : RankRow := ⟨259512229402444357352478392854987422915, 259512229402444357352478392854987422915, [[], [.square ⟨10⟩], [.square ⟨11⟩], [.square ⟨11⟩, .square ⟨10⟩], [.square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩], [.square ⟨11⟩, .square ⟨11⟩, .square ⟨11⟩, .square ⟨10⟩]]⟩

theorem rankRow141_checked : rankRow141.checked := by
  decide +kernel

def rankRow142 : RankRow := ⟨260215927645423530883757052741940396995, 1334440654591915542993625911497130241, [[], [.comm ⟨1⟩ ⟨8⟩]]⟩

theorem rankRow142_checked : rankRow142.checked := by
  decide +kernel

def rankRow143 : RankRow := ⟨260215927645423530883757052741940396995, 1339653234169539050632727095844930049, [[], [.square ⟨9⟩]]⟩

theorem rankRow143_checked : rankRow143.checked := by
  decide +kernel

def rankRow144 : RankRow := ⟨260215927645423530883757052741940396995, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩

theorem rankRow144_checked : rankRow144.checked := by
  decide +kernel

def rankRow145 : RankRow := ⟨260215927645423530883757052741940396995, 1996438260950101013159476323667705857, [[], [.square ⟨15⟩]]⟩

theorem rankRow145_checked : rankRow145.checked := by
  decide +kernel

def rankRow146 : RankRow := ⟨260215927645423530883757052741940396995, 3987684225042876106063574181447991299, [[], [.square ⟨25⟩]]⟩

theorem rankRow146_checked : rankRow146.checked := by
  decide +kernel

def rankRow147 : RankRow := ⟨260215927645423530883757052741940396995, 4003321963775746628980877734491390723, [[], [.square ⟨9⟩], [.square ⟨17⟩], [.comm ⟨6⟩ ⟨8⟩]]⟩

theorem rankRow147_checked : rankRow147.checked := by
  decide +kernel

def rankRow148 : RankRow := ⟨260215927645423530883757052741940396995, 4988499503946589572771001576225554435, [[], [.square ⟨14⟩], [.square ⟨15⟩], [.square ⟨23⟩]]⟩

theorem rankRow148_checked : rankRow148.checked := by
  decide +kernel

def rankRow149 : RankRow := ⟨260215927645423530883757052741940396995, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow149_checked : rankRow149.checked := by
  decide +kernel

def rankRow150 : RankRow := ⟨260215927645423530883757052741940396995, 86738642548474510294585684247313465665, [[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨8⟩]]⟩

theorem rankRow150_checked : rankRow150.checked := by
  decide +kernel

def rankRow151 : RankRow := ⟨260215927645423530883757052741940396995, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩

theorem rankRow151_checked : rankRow151.checked := by
  decide +kernel

def rankRow152 : RankRow := ⟨260215927645423530883757052741940396995, 171470421676843672560733689802263625857, [[], [.square ⟨31⟩]]⟩

theorem rankRow152_checked : rankRow152.checked := by
  decide +kernel

def rankRow153 : RankRow := ⟨260215927645423530883757052741940396995, 171814451928966824064914367969218413185, [[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨17⟩]]⟩

theorem rankRow153_checked : rankRow153.checked := by
  decide +kernel

def rankRow154 : RankRow := ⟨260215927645423530883757052741940396995, 172142844442357105046177742583129801089, [[], [.square ⟨15⟩], [.square ⟨23⟩], [.comm ⟨1⟩ ⟨8⟩]]⟩

theorem rankRow154_checked : rankRow154.checked := by
  decide +kernel

def rankRow155 : RankRow := ⟨260215927645423530883757052741940396995, 259199474627786946894132321794119434435, [[], [.square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨6⟩]]⟩

theorem rankRow155_checked : rankRow155.checked := by
  decide +kernel

def rankRow156 : RankRow := ⟨260215927645423530883757052741940396995, 260215927645423530883757052741940396995, [[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨15⟩], [.square ⟨15⟩, .square ⟨9⟩], [.square ⟨15⟩, .square ⟨14⟩], [.square ⟨15⟩, .square ⟨14⟩, .square ⟨9⟩], [.square ⟨15⟩, .square ⟨14⟩, .square ⟨9⟩, .square ⟨15⟩]]⟩

theorem rankRow156_checked : rankRow156.checked := by
  decide +kernel

def rankRow157 : RankRow := ⟨338953138925153547590470800371487867135, 338953138925153547590470800371487867135, [[], [.square ⟨3⟩]]⟩

theorem rankRow157_checked : rankRow157.checked := by
  decide +kernel

def rankRow158 : RankRow := ⟨338953159128334988727876886729473392895, 112984386376111662909292295576491130965, [[], [.comm ⟨1⟩ ⟨2⟩]]⟩

theorem rankRow158_checked : rankRow158.checked := by
  decide +kernel

def rankRow159 : RankRow := ⟨338953159128334988727876886729473392895, 112984393110505476621760991029152972885, [[], [.square ⟨25⟩]]⟩

theorem rankRow159_checked : rankRow159.checked := by
  decide +kernel

def rankRow160 : RankRow := ⟨338953159128334988727876886729473392895, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩

theorem rankRow160_checked : rankRow160.checked := by
  decide +kernel

def rankRow161 : RankRow := ⟨338953159128334988727876886729473392895, 139568951441640543794550380363545313385, [[], [.square ⟨3⟩]]⟩

theorem rankRow161_checked : rankRow161.checked := by
  decide +kernel

def rankRow162 : RankRow := ⟨338953159128334988727876886729473392895, 259199463931748346072102632368310845635, [[], [.square ⟨27⟩]]⟩

theorem rankRow162_checked : rankRow162.checked := by
  decide +kernel

def rankRow163 : RankRow := ⟨338953159128334988727876886729473392895, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩

theorem rankRow163_checked : rankRow163.checked := by
  decide +kernel

def rankRow164 : RankRow := ⟨338953159128334988727876886729473392895, 338953138925153547590470800371487867135, [[], [.square ⟨3⟩]]⟩

theorem rankRow164_checked : rankRow164.checked := by
  decide +kernel

def rankRow165 : RankRow := ⟨338953159128334988727876886729473392895, 338953159128334988727876886729473392895, [[], [.square ⟨3⟩], [.square ⟨25⟩], [.square ⟨25⟩, .square ⟨3⟩]]⟩

theorem rankRow165_checked : rankRow165.checked := by
  decide +kernel

def rankRow166 : RankRow := ⟨338953159128644469015403805423079260415, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩

theorem rankRow166_checked : rankRow166.checked := by
  decide +kernel

def rankRow167 : RankRow := ⟨338953159128644469015403805423079260415, 86399824875898641093384605432000020545, [[], [.square ⟨43⟩]]⟩

theorem rankRow167_checked : rankRow167.checked := by
  decide +kernel

def rankRow168 : RankRow := ⟨338953159128644469015403805423079260415, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow168_checked : rankRow168.checked := by
  decide +kernel

def rankRow169 : RankRow := ⟨338953159128644469015403805423079260415, 86399824876007869430158812029743267905, [[], [.square ⟨47⟩]]⟩

theorem rankRow169_checked : rankRow169.checked := by
  decide +kernel

def rankRow170 : RankRow := ⟨338953159128644469015403805423079260415, 112984386376111662909292295576491130965, [[], [.comm ⟨1⟩ ⟨2⟩]]⟩

theorem rankRow170_checked : rankRow170.checked := by
  decide +kernel

def rankRow171 : RankRow := ⟨338953159128644469015403805423079260415, 112984386376214823005134601807693086805, [[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨2⟩]]⟩

theorem rankRow171_checked : rankRow171.checked := by
  decide +kernel

def rankRow172 : RankRow := ⟨338953159128644469015403805423079260415, 112984386376317983100976908038895042645, [[], [.square ⟨43⟩], [.square ⟨45⟩], [.comm ⟨1⟩ ⟨2⟩]]⟩

theorem rankRow172_checked : rankRow172.checked := by
  decide +kernel

def rankRow173 : RankRow := ⟨338953159128644469015403805423079260415, 139568947876373230652655188653312573545, [[], [.square ⟨3⟩]]⟩

theorem rankRow173_checked : rankRow173.checked := by
  decide +kernel

def rankRow174 : RankRow := ⟨338953159128644469015403805423079260415, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩

theorem rankRow174_checked : rankRow174.checked := by
  decide +kernel

def rankRow175 : RankRow := ⟨338953159128644469015403805423079260415, 139568947876555277880612199649551319145, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨42⟩]]⟩

theorem rankRow175_checked : rankRow175.checked := by
  decide +kernel

def rankRow176 : RankRow := ⟨338953159128644469015403805423079260415, 259199474627550285497788207499009065155, [[], [.square ⟨25⟩]]⟩

theorem rankRow176_checked : rankRow176.checked := by
  decide +kernel

def rankRow177 : RankRow := ⟨338953159128644469015403805423079260415, 259199474627623104388971011897504563395, [[], [.square ⟨25⟩], [.square ⟨42⟩], [.square ⟨43⟩]]⟩

theorem rankRow177_checked : rankRow177.checked := by
  decide +kernel

def rankRow178 : RankRow := ⟨338953159128644469015403805423079260415, 259199474627786946894132321794119434435, [[], [.square ⟨25⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨40⟩]]⟩

theorem rankRow178_checked : rankRow178.checked := by
  decide +kernel

def rankRow179 : RankRow := ⟨338953159128644469015403805423079260415, 338953159128334988727876886729473392895, [[], [.square ⟨3⟩], [.square ⟨25⟩], [.comm ⟨40⟩ ⟨2⟩]]⟩

theorem rankRow179_checked : rankRow179.checked := by
  decide +kernel

def rankRow180 : RankRow := ⟨338953159128644469015403805423079260415, 338953159128644469015403805423079260415, [[], [.square ⟨3⟩], [.square ⟨25⟩], [.square ⟨42⟩], [.square ⟨42⟩, .square ⟨3⟩], [.square ⟨42⟩, .square ⟨25⟩], [.square ⟨42⟩, .square ⟨25⟩, .square ⟨3⟩], [.square ⟨42⟩, .square ⟨25⟩, .square ⟨3⟩, .square ⟨42⟩]]⟩

theorem rankRow180_checked : rankRow180.checked := by
  decide +kernel

def rankRow181 : RankRow := ⟨340282366920938463463374607431768211455, 1334440654591915542993625911497130241, [[], [.comm ⟨1⟩ ⟨8⟩]]⟩

theorem rankRow181_checked : rankRow181.checked := by
  decide +kernel

def rankRow182 : RankRow := ⟨340282366920938463463374607431768211455, 1350078397115066241734634972167537665, [[], [.square ⟨10⟩]]⟩

theorem rankRow182_checked : rankRow182.checked := by
  decide +kernel

def rankRow183 : RankRow := ⟨340282366920938463463374607431768211455, 1412629344618907653240327405927665665, [[], [.square ⟨46⟩]]⟩

theorem rankRow183_checked : rankRow183.checked := by
  decide +kernel

def rankRow184 : RankRow := ⟨340282366920938463463374607431768211455, 1662833167982196524257000525408518145, [[], [.square ⟨14⟩]]⟩

theorem rankRow184_checked : rankRow184.checked := by
  decide +kernel

def rankRow185 : RankRow := ⟨340282366920938463463374607431768211455, 86399824875874368129657003965834854465, [[], [.square ⟨42⟩]]⟩

theorem rankRow185_checked : rankRow185.checked := by
  decide +kernel

def rankRow186 : RankRow := ⟨340282366920938463463374607431768211455, 86399824875928982298044107264706478145, [[], [.square ⟨46⟩]]⟩

theorem rankRow186_checked : rankRow186.checked := by
  decide +kernel

def rankRow187 : RankRow := ⟨340282366920938463463374607431768211455, 86504076467481452450826130951662474305, [[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨10⟩]]⟩

theorem rankRow187_checked : rankRow187.checked := by
  decide +kernel

def rankRow188 : RankRow := ⟨340282366920938463463374607431768211455, 86608328059033922603608154638618470465, [[], [.square ⟨11⟩], [.square ⟨13⟩], [.comm ⟨2⟩ ⟨11⟩]]⟩

theorem rankRow188_checked : rankRow188.checked := by
  decide +kernel

def rankRow189 : RankRow := ⟨340282366920938463463374607431768211455, 86738642548474510294585684247313465665, [[], [.square ⟨14⟩], [.square ⟨38⟩], [.comm ⟨1⟩ ⟨8⟩]]⟩

theorem rankRow189_checked : rankRow189.checked := by
  decide +kernel

def rankRow190 : RankRow := ⟨340282366920938463463374607431768211455, 87077460221020038291127261229920453185, [[], [.square ⟨9⟩], [.square ⟨15⟩], [.square ⟨17⟩]]⟩

theorem rankRow190_checked : rankRow190.checked := by
  decide +kernel

def rankRow191 : RankRow := ⟨340282366920938463463374607431768211455, 112984386376111662909292295576491130965, [[], [.comm ⟨1⟩ ⟨2⟩]]⟩

theorem rankRow191_checked : rankRow191.checked := by
  decide +kernel

def rankRow192 : RankRow := ⟨340282366920938463463374607431768211455, 112984386376214823005134601807693086805, [[], [.square ⟨42⟩], [.square ⟨44⟩], [.comm ⟨1⟩ ⟨2⟩]]⟩

theorem rankRow192_checked : rankRow192.checked := by
  decide +kernel

def rankRow193 : RankRow := ⟨340282366920938463463374607431768211455, 113427455640312821154458202477256070485, [[], [.square ⟨10⟩], [.square ⟨36⟩], [.comm ⟨1⟩ ⟨2⟩], [.comm ⟨1⟩ ⟨8⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨10⟩], [.comm ⟨1⟩ ⟨8⟩, .square ⟨36⟩], [.comm ⟨1⟩ ⟨8⟩, .comm ⟨1⟩ ⟨2⟩]]⟩

theorem rankRow193_checked : rankRow193.checked := by
  decide +kernel

def rankRow194 : RankRow := ⟨340282366920938463463374607431768211455, 113870524904410819303781803146819054165, [[], [.square ⟨9⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨9⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨9⟩]]⟩

theorem rankRow194_checked : rankRow194.checked := by
  decide +kernel

def rankRow195 : RankRow := ⟨340282366920938463463374607431768211455, 139568947876500663712225096350679695465, [[], [.square ⟨3⟩], [.square ⟨27⟩], [.square ⟨43⟩]]⟩

theorem rankRow195_checked : rankRow195.checked := by
  decide +kernel

def rankRow196 : RankRow := ⟨340282366920938463463374607431768211455, 140116268732151132014330720707198675305, [[], [.square ⟨3⟩], [.square ⟨11⟩], [.square ⟨13⟩], [.square ⟨13⟩, .square ⟨3⟩], [.square ⟨13⟩, .square ⟨11⟩], [.square ⟨13⟩, .square ⟨13⟩], [.square ⟨13⟩, .square ⟨13⟩, .square ⟨3⟩]]⟩

theorem rankRow196_checked : rankRow196.checked := by
  decide +kernel

def rankRow197 : RankRow := ⟨340282366920938463463374607431768211455, 140350834813144189858090274002849666665, [[], [.square ⟨3⟩], [.square ⟨9⟩], [.square ⟨10⟩], [.square ⟨10⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩]]⟩

theorem rankRow197_checked : rankRow197.checked := by
  decide +kernel

def rankRow198 : RankRow := ⟨340282366920938463463374607431768211455, 259199474627786946894132321794119434435, [[], [.square ⟨25⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨40⟩]]⟩

theorem rankRow198_checked : rankRow198.checked := by
  decide +kernel

def rankRow199 : RankRow := ⟨340282366920938463463374607431768211455, 259512229402444357352478392854987422915, [[], [.square ⟨10⟩], [.square ⟨11⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨10⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨11⟩, .square ⟨11⟩]]⟩

theorem rankRow199_checked : rankRow199.checked := by
  decide +kernel

def rankRow200 : RankRow := ⟨340282366920938463463374607431768211455, 260215927645423530883757052741940396995, [[], [.square ⟨9⟩], [.square ⟨14⟩], [.square ⟨15⟩], [.comm ⟨2⟩ ⟨1⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨9⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨14⟩], [.comm ⟨2⟩ ⟨1⟩, .square ⟨15⟩]]⟩

theorem rankRow200_checked : rankRow200.checked := by
  decide +kernel

def rankRow201 : RankRow := ⟨340282366920938463463374607431768211455, 338953159128644469015403805423079260415, [[], [.square ⟨3⟩], [.square ⟨25⟩], [.square ⟨42⟩], [.comm ⟨8⟩ ⟨1⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨3⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨25⟩], [.comm ⟨8⟩ ⟨1⟩, .square ⟨42⟩]]⟩

theorem rankRow201_checked : rankRow201.checked := by
  decide +kernel

def rankRow202 : RankRow := ⟨340282366920938463463374607431768211455, 340282366920938463463374607431768211455, [[], [.square ⟨3⟩], [.square ⟨9⟩], [.square ⟨10⟩], [.square ⟨10⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩], [.square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩, .square ⟨9⟩, .square ⟨3⟩, .square ⟨10⟩]]⟩

theorem rankRow202_checked : rankRow202.checked := by
  decide +kernel

end Erdos1162.TreeSylowEight

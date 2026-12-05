module

public import Erdos1162.ElementaryEightSeedCheck
import Mathlib.Tactic.FinCases

/-!
# Seed rows of the regular eight-label menu

Data: the 47 seed rows `regularRow0` to `regularRow46`, each a mask with three seeds and a basis
written through their translates, and each with a kernel check of `SeedRow.check`
(`regularRow0_checked` and so on). They are packaged as `regularCertifiedRows` and `regularRows`.
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def regularRow0 : SeedRow := ⟨1, ![0, 0, 0], []⟩

theorem regularRow0_checked : regularRow0.check = true := by
  decide +kernel

def regularRow1 : SeedRow := ⟨57896044618658097711785492504343953926634992332820282019728792003956564819969, ![255, 0, 0], [(255, 1)]⟩

theorem regularRow1_checked : regularRow1.check = true := by
  decide +kernel

def regularRow2 : SeedRow := ⟨57896044618658097711785492504345381174327698333266159513001582346987450138625, ![105, 0, 0], [(105, 1), (150, 8)]⟩

theorem regularRow2_checked : regularRow2.check = true := by
  decide +kernel

def regularRow3 : SeedRow := ⟨57896044618658097711785492504355371908176640016939350708397305571034439614465, ![102, 0, 0], [(102, 1), (153, 8)]⟩

theorem regularRow3_checked : regularRow3.check = true := by
  decide +kernel

def regularRow4 : SeedRow := ⟨57896044618658097711785492551112006321223885715339434606689134013221305319425, ![90, 0, 0], [(90, 1), (165, 8)]⟩

theorem regularRow4_checked : regularRow4.check = true := by
  decide +kernel

def regularRow5 : SeedRow := ⟨57896044618658097711785494000921630553479580573393589406828831799765079425025, ![85, 0, 0], [(85, 1), (170, 8)]⟩

theorem regularRow5_checked : regularRow5.check = true := by
  decide +kernel

def regularRow6 : SeedRow := ⟨57896044618658097762002306387437400037321307718481613348548788481173447770113, ![60, 0, 0], [(60, 1), (195, 64)]⟩

theorem regularRow6_checked : regularRow6.check = true := by
  decide +kernel

def regularRow7 : SeedRow := ⟨57896044618658123422794200648188362598028469791421922374976694780441743327233, ![51, 0, 0], [(51, 1), (204, 64)]⟩

theorem regularRow7_checked : regularRow7.check = true := by
  decide +kernel

def regularRow8 : SeedRow := ⟨57897811465722876096115075801844696845150819816717157638686913610157857472513, ![15, 0, 0], [(15, 1), (240, 4096)]⟩

theorem regularRow8_checked : regularRow8.check = true := by
  decide +kernel

def regularRow9 : SeedRow := ⟨57896044618658097762002306434216870413451848785119834624177644057516063064065, ![60, 90, 0], [(60, 1), (90, 2), (165, 16)]⟩

theorem regularRow9_checked : regularRow9.check = true := by
  decide +kernel

def regularRow10 : SeedRow := ⟨57896044618658097762002307884016503911858601959500798228921618620012847693825, ![60, 85, 0], [(60, 1), (85, 2), (170, 16)]⟩

theorem regularRow10_checked : regularRow10.check = true := by
  decide +kernel

def regularRow11 : SeedRow := ⟨57896044618658123422794200694957842240310069174386952455209827132737369145345, ![51, 90, 0], [(51, 1), (90, 2), (165, 16)]⟩

theorem regularRow11_checked : regularRow11.check = true := by
  decide +kernel

def regularRow12 : SeedRow := ⟨57896044618658123422794202144777457206414705716114298450745248143328132726785, ![51, 85, 0], [(51, 1), (85, 2), (170, 16)]⟩

theorem regularRow12_checked : regularRow12.check = true := by
  decide +kernel

def regularRow13 : SeedRow := ⟨57897811465722876096115075801857542074385173501282103820628217520266617585665, ![15, 102, 0], [(15, 1), (102, 2), (153, 16)]⟩

theorem regularRow13_checked : regularRow13.check = true := by
  decide +kernel

def regularRow14 : SeedRow := ⟨57897811465722876096115077345190425866584301439809617612747295415231112577025, ![15, 85, 0], [(15, 1), (85, 2), (170, 16)]⟩

theorem regularRow14_checked : regularRow14.check = true := by
  decide +kernel

def regularRow15 : SeedRow := ⟨57897811465722901857340597828782551627230612660980129322754812863859918929921, ![15, 51, 0], [(15, 1), (51, 2), (204, 128)]⟩

theorem regularRow15_checked : regularRow15.check = true := by
  decide +kernel

def regularRow16 : SeedRow := ⟨57896044672579662261654335435694508282052354954796628617839430880990104387585, ![30, 0, 0], [(30, 1), (45, 8), (75, 64), (135, 512)]⟩

theorem regularRow16_checked : regularRow16.check = true := by
  decide +kernel

def regularRow17 : SeedRow := ⟨57896044726498732843699940405300834991611974627454136192837269493045090320385, ![29, 0, 0], [(29, 1), (46, 8), (71, 64), (139, 512)]⟩

theorem regularRow17_checked : regularRow17.check = true := by
  decide +kernel

def regularRow18 : SeedRow := ⟨57896045050122556728081293347329274355556828548907725007126032878552884445185, ![27, 0, 0], [(27, 1), (39, 8), (78, 64), (141, 512)]⟩

theorem regularRow18_checked : regularRow18.check = true := by
  decide +kernel

def regularRow19 : SeedRow := ⟨57896048070373769491417295362101480869679047472698551317454488802455720034305, ![24, 0, 0], [(24, 1), (36, 8), (66, 64), (129, 512)]⟩

theorem regularRow19_checked : regularRow19.check = true := by
  decide +kernel

def regularRow20 : SeedRow := ⟨57896051520411026570795761817026574614608430242255027920023190907982010384385, ![23, 0, 0], [(23, 1), (43, 8), (77, 64), (142, 512)]⟩

theorem regularRow20_checked : regularRow20.check = true := by
  decide +kernel

def regularRow21 : SeedRow := ⟨57896099832681528233916161389259031334266668903882810905563237081852777857025, ![20, 0, 0], [(20, 1), (40, 8), (65, 64), (130, 512)]⟩

theorem regularRow21_checked : regularRow21.check = true := by
  decide +kernel

def regularRow22 : SeedRow := ⟨57896265481281207387635318520139115993201473749201845233803276025034671652865, ![18, 0, 0], [(18, 1), (33, 8), (72, 64), (132, 512)]⟩

theorem regularRow22_checked : regularRow22.check = true := by
  decide +kernel

def regularRow23 : SeedRow := ⟨57896486333794311352466587372716853682903935386526539088661048023915243372545, ![17, 0, 0], [(17, 1), (34, 8), (68, 64), (136, 512)]⟩

theorem regularRow23_checked : regularRow23.check = true := by
  decide +kernel

def regularRow24 : SeedRow := ⟨57897811465722879711725676928010068094293779209950714834035983915626493149185, ![54, 0, 0], [(54, 1), (57, 8), (201, 64), (99, 4096)]⟩

theorem regularRow24_checked : regularRow24.check = true := by
  decide +kernel

def regularRow25 : SeedRow := ⟨57897811465722882724734514368195148291004380716505354123905075217942620176385, ![53, 0, 0], [(53, 1), (58, 8), (197, 64), (83, 4096)]⟩

theorem regularRow25_checked : regularRow25.check = true := by
  decide +kernel

def regularRow26 : SeedRow := ⟨57897811465722901857340598670631044316760341968005690642164987380614421315585, ![86, 0, 0], [(86, 1), (169, 8), (89, 64), (101, 4096)]⟩

theorem regularRow26_checked : regularRow26.check = true := by
  decide +kernel

def regularRow27 : SeedRow := ⟨57897811465722901857340599372141125877898447968637535478756498579041934147585, ![15, 51, 85], [(15, 1), (51, 2), (85, 4), (170, 32)]⟩

theorem regularRow27_checked : regularRow27.check = true := by
  decide +kernel

def regularRow28 : SeedRow := ⟨58915515375035225469955055163016236258912456811835101722510755453242347389505, ![6, 0, 0], [(6, 1), (9, 8), (96, 4096), (144, 32768)]⟩

theorem regularRow28_checked : regularRow28.check = true := by
  decide +kernel

def regularRow29 : SeedRow := ⟨59763601966128849948155087397922101515655851051498169802584934452475566523425, ![5, 0, 0], [(5, 1), (10, 8), (80, 4096), (160, 32768)]⟩

theorem regularRow29_checked : regularRow29.check = true := by
  decide +kernel

def regularRow30 : SeedRow := ⟨65148951819573596840297217657973439351170215665778458784980668009423615070217, ![3, 0, 0], [(3, 1), (12, 64), (48, 4096), (192, 262144)]⟩

theorem regularRow30_checked : regularRow30.check = true := by
  decide +kernel

def regularRow31 : SeedRow := ⟨57897821819191502395549043682835440535282228113351445467878890174447538438145, ![15, 23, 0], [(15, 1), (23, 2), (43, 16), (77, 128), (142, 1024)]⟩

theorem regularRow31_checked : regularRow31.check = true := by
  decide +kernel

def regularRow32 : SeedRow := ⟨57897867111210791295333438340696423744004741502426474933602531299421901062145, ![15, 20, 0], [(15, 1), (20, 2), (40, 16), (65, 128), (130, 1024)]⟩

theorem regularRow32_checked : regularRow32.check = true := by
  decide +kernel

def regularRow33 : SeedRow := ⟨57898032436186595243087456907665392382091757996519611994977389831646957830145, ![15, 18, 0], [(15, 1), (18, 2), (33, 16), (72, 128), (132, 1024)]⟩

theorem regularRow33_checked : regularRow33.check = true := by
  decide +kernel

def regularRow34 : SeedRow := ⟨57898253234780628625873117890997573430025326877732106283766481197291016454145, ![15, 17, 0], [(15, 1), (17, 2), (34, 16), (68, 128), (136, 1024)]⟩

theorem regularRow34_checked : regularRow34.check = true := by
  decide +kernel

def regularRow35 : SeedRow := ⟨58915515375035257859800017299637426279044938494413783683915894209693666542145, ![6, 51, 0], [(6, 1), (51, 2), (9, 8), (204, 128), (96, 4096)]⟩

theorem regularRow35_checked : regularRow35.check = true := by
  decide +kernel

def regularRow36 : SeedRow := ⟨59763601966128879324991209007692443754679475350467184889882826116681768666145, ![5, 51, 0], [(5, 1), (51, 2), (10, 8), (204, 128), (80, 4096)]⟩

theorem regularRow36_checked : regularRow36.check = true := by
  decide +kernel

def regularRow37 : SeedRow := ⟨65148951819573596840297220043180506291367780280461426260392528241360132673545, ![3, 85, 0], [(3, 1), (85, 2), (170, 16), (12, 64), (48, 4096)]⟩

theorem regularRow37_checked : regularRow37.check = true := by
  decide +kernel

def regularRow38 : SeedRow := ⟨58915791990986840683539713803716990649344542056084799654982818182678657139265, ![6, 18, 0], [(6, 1), (18, 2), (9, 8), (33, 16), (72, 128), (132, 1024)]⟩

theorem regularRow38_checked : regularRow38.check = true := by
  decide +kernel

def regularRow39 : SeedRow := ⟨58915967497561585166540980129188188488555597548222264478048268423348353139265, ![6, 17, 0], [(6, 1), (17, 2), (9, 8), (34, 16), (68, 128), (136, 1024)]⟩

theorem regularRow39_checked : regularRow39.check = true := by
  decide +kernel

def regularRow40 : SeedRow := ⟨59763833290061173248946510853911024916256565523063171395226108964692396639265, ![5, 18, 0], [(5, 1), (18, 2), (10, 8), (33, 16), (72, 128), (132, 1024)]⟩

theorem regularRow40_checked : regularRow40.check = true := by
  decide +kernel

def regularRow41 : SeedRow := ⟨59764099380674495531516566495104189172912647793350695149738841455310817887265, ![5, 17, 0], [(5, 1), (17, 2), (10, 8), (34, 16), (68, 128), (136, 1024)]⟩

theorem regularRow41_checked : regularRow41.check = true := by
  decide +kernel

def regularRow42 : SeedRow := ⟨65149017818530086816498503322430118814857853958964275704360952557145703878665, ![3, 20, 0], [(3, 1), (20, 2), (40, 16), (12, 64), (65, 128), (130, 1024)]⟩

theorem regularRow42_checked : regularRow42.check = true := by
  decide +kernel

def regularRow43 : SeedRow := ⟨65149614559095016994576596097561220347687969217438073581623402112214238662665, ![3, 17, 0], [(3, 1), (17, 2), (34, 16), (12, 64), (68, 128), (136, 1024)]⟩

theorem regularRow43_checked : regularRow43.check = true := by
  decide +kernel

def regularRow44 : SeedRow := ⟨68032446229291930310407247606228124569295298188067323876678251409651699586665, ![3, 5, 0], [(3, 1), (5, 2), (10, 16), (48, 4096), (80, 8192), (160, 65536)]⟩

theorem regularRow44_checked : regularRow44.check = true := by
  decide +kernel

def regularRow45 : SeedRow := ⟨68033174967769840440887906939858451149105560803546820641877549596291376780905, ![3, 5, 17], [(3, 1), (5, 2), (17, 4), (10, 16), (34, 32), (68, 256), (136, 2048)]⟩

theorem regularRow45_checked : regularRow45.check = true := by
  decide +kernel

def regularRow46 : SeedRow := ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, ![1, 0, 0], [(1, 1), (2, 8), (4, 64), (8, 512), (16, 4096), (32, 32768), (64, 262144), (128, 2097152)]⟩

theorem regularRow46_checked : regularRow46.check = true := by
  decide +kernel

def regularCertifiedRows : Fin 47 → CertifiedRow := ![
  ⟨regularRow0,regularRow0_checked⟩,
  ⟨regularRow1,regularRow1_checked⟩,
  ⟨regularRow2,regularRow2_checked⟩,
  ⟨regularRow3,regularRow3_checked⟩,
  ⟨regularRow4,regularRow4_checked⟩,
  ⟨regularRow5,regularRow5_checked⟩,
  ⟨regularRow6,regularRow6_checked⟩,
  ⟨regularRow7,regularRow7_checked⟩,
  ⟨regularRow8,regularRow8_checked⟩,
  ⟨regularRow9,regularRow9_checked⟩,
  ⟨regularRow10,regularRow10_checked⟩,
  ⟨regularRow11,regularRow11_checked⟩,
  ⟨regularRow12,regularRow12_checked⟩,
  ⟨regularRow13,regularRow13_checked⟩,
  ⟨regularRow14,regularRow14_checked⟩,
  ⟨regularRow15,regularRow15_checked⟩,
  ⟨regularRow16,regularRow16_checked⟩,
  ⟨regularRow17,regularRow17_checked⟩,
  ⟨regularRow18,regularRow18_checked⟩,
  ⟨regularRow19,regularRow19_checked⟩,
  ⟨regularRow20,regularRow20_checked⟩,
  ⟨regularRow21,regularRow21_checked⟩,
  ⟨regularRow22,regularRow22_checked⟩,
  ⟨regularRow23,regularRow23_checked⟩,
  ⟨regularRow24,regularRow24_checked⟩,
  ⟨regularRow25,regularRow25_checked⟩,
  ⟨regularRow26,regularRow26_checked⟩,
  ⟨regularRow27,regularRow27_checked⟩,
  ⟨regularRow28,regularRow28_checked⟩,
  ⟨regularRow29,regularRow29_checked⟩,
  ⟨regularRow30,regularRow30_checked⟩,
  ⟨regularRow31,regularRow31_checked⟩,
  ⟨regularRow32,regularRow32_checked⟩,
  ⟨regularRow33,regularRow33_checked⟩,
  ⟨regularRow34,regularRow34_checked⟩,
  ⟨regularRow35,regularRow35_checked⟩,
  ⟨regularRow36,regularRow36_checked⟩,
  ⟨regularRow37,regularRow37_checked⟩,
  ⟨regularRow38,regularRow38_checked⟩,
  ⟨regularRow39,regularRow39_checked⟩,
  ⟨regularRow40,regularRow40_checked⟩,
  ⟨regularRow41,regularRow41_checked⟩,
  ⟨regularRow42,regularRow42_checked⟩,
  ⟨regularRow43,regularRow43_checked⟩,
  ⟨regularRow44,regularRow44_checked⟩,
  ⟨regularRow45,regularRow45_checked⟩,
  ⟨regularRow46,regularRow46_checked⟩]

def regularRows : Fin 47 → SeedRow := fun i => (regularCertifiedRows i).val

end Erdos1162.ElementaryEightModule

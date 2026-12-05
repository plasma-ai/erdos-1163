module

public import Erdos1162.ElementaryEightSaturationCheck
import Mathlib.Tactic.FinCases

/-!
# Head certificates for the regular eight-label menu

Data: the head certificates `regularHead0` to `regularHead46`, one for each row of `regularRows`,
each with a kernel check (`regularHead0_checked` and so on), collected in `regularHeads` with
`regularHeads_checked`. `ElementaryEightSaturation` derives `regular_saturation` from them.
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def regularHead0 : HeadCertificate 47 := .low []

theorem regularHead0_checked : regularHead0.check regularRows 0 = true := by
  decide +kernel

def regularHead1 : HeadCertificate 47 := .low []

theorem regularHead1_checked : regularHead1.check regularRows 1 = true := by
  decide +kernel

def regularHead2 : HeadCertificate 47 := .low [(1, 105)]

theorem regularHead2_checked : regularHead2.check regularRows 2 = true := by
  decide +kernel

def regularHead3 : HeadCertificate 47 := .low [(1, 102)]

theorem regularHead3_checked : regularHead3.check regularRows 3 = true := by
  decide +kernel

def regularHead4 : HeadCertificate 47 := .low [(1, 90)]

theorem regularHead4_checked : regularHead4.check regularRows 4 = true := by
  decide +kernel

def regularHead5 : HeadCertificate 47 := .low [(1, 85)]

theorem regularHead5_checked : regularHead5.check regularRows 5 = true := by
  decide +kernel

def regularHead6 : HeadCertificate 47 := .low [(2, 60)]

theorem regularHead6_checked : regularHead6.check regularRows 6 = true := by
  decide +kernel

def regularHead7 : HeadCertificate 47 := .low [(2, 51)]

theorem regularHead7_checked : regularHead7.check regularRows 7 = true := by
  decide +kernel

def regularHead8 : HeadCertificate 47 := .low [(4, 15)]

theorem regularHead8_checked : regularHead8.check regularRows 8 = true := by
  decide +kernel

def regularHead9 : HeadCertificate 47 := .low [(1, 90)]

theorem regularHead9_checked : regularHead9.check regularRows 9 = true := by
  decide +kernel

def regularHead10 : HeadCertificate 47 := .low [(1, 85)]

theorem regularHead10_checked : regularHead10.check regularRows 10 = true := by
  decide +kernel

def regularHead11 : HeadCertificate 47 := .low [(1, 90)]

theorem regularHead11_checked : regularHead11.check regularRows 11 = true := by
  decide +kernel

def regularHead12 : HeadCertificate 47 := .low [(1, 85)]

theorem regularHead12_checked : regularHead12.check regularRows 12 = true := by
  decide +kernel

def regularHead13 : HeadCertificate 47 := .low [(1, 102)]

theorem regularHead13_checked : regularHead13.check regularRows 13 = true := by
  decide +kernel

def regularHead14 : HeadCertificate 47 := .low [(1, 85)]

theorem regularHead14_checked : regularHead14.check regularRows 14 = true := by
  decide +kernel

def regularHead15 : HeadCertificate 47 := .low [(2, 51)]

theorem regularHead15_checked : regularHead15.check regularRows 15 = true := by
  decide +kernel

def regularHead16 : HeadCertificate 47 := .low [(1, 30), (1, 75), (2, 30)]

theorem regularHead16_checked : regularHead16.check regularRows 16 = true := by
  decide +kernel

def regularHead17 : HeadCertificate 47 := .low [(1, 29), (1, 71), (2, 29)]

theorem regularHead17_checked : regularHead17.check regularRows 17 = true := by
  decide +kernel

def regularHead18 : HeadCertificate 47 := .low [(1, 27), (1, 78), (2, 27)]

theorem regularHead18_checked : regularHead18.check regularRows 18 = true := by
  decide +kernel

def regularHead19 : HeadCertificate 47 := .low [(1, 24), (1, 66), (2, 24)]

theorem regularHead19_checked : regularHead19.check regularRows 19 = true := by
  decide +kernel

def regularHead20 : HeadCertificate 47 := .low [(1, 23), (1, 77), (2, 23)]

theorem regularHead20_checked : regularHead20.check regularRows 20 = true := by
  decide +kernel

def regularHead21 : HeadCertificate 47 := .low [(1, 20), (1, 65), (2, 20)]

theorem regularHead21_checked : regularHead21.check regularRows 21 = true := by
  decide +kernel

def regularHead22 : HeadCertificate 47 := .low [(1, 18), (1, 72), (2, 18)]

theorem regularHead22_checked : regularHead22.check regularRows 22 = true := by
  decide +kernel

def regularHead23 : HeadCertificate 47 := .low [(1, 17), (1, 68), (2, 17)]

theorem regularHead23_checked : regularHead23.check regularRows 23 = true := by
  decide +kernel

def regularHead24 : HeadCertificate 47 := .low [(1, 54), (1, 85), (4, 54)]

theorem regularHead24_checked : regularHead24.check regularRows 24 = true := by
  decide +kernel

def regularHead25 : HeadCertificate 47 := .low [(1, 53), (1, 83), (4, 53)]

theorem regularHead25_checked : regularHead25.check regularRows 25 = true := by
  decide +kernel

def regularHead26 : HeadCertificate 47 := .low [(1, 86), (2, 86), (4, 86)]

theorem regularHead26_checked : regularHead26.check regularRows 26 = true := by
  decide +kernel

def regularHead27 : HeadCertificate 47 := .high [3, 5, 17] [
  ⟨31, [0, 7], [⟨1, 23, 5⟩, ⟨2, 23, 3⟩, ⟨3, 23, 3⟩, ⟨4, 23, 3⟩, ⟨5, 23, 3⟩, ⟨6, 23, 5⟩]⟩,
  ⟨32, [0, 6], [⟨1, 20, 5⟩, ⟨2, 20, 3⟩, ⟨3, 20, 3⟩, ⟨4, 20, 3⟩, ⟨5, 20, 3⟩, ⟨7, 20, 5⟩]⟩,
  ⟨33, [0, 5], [⟨1, 18, 5⟩, ⟨2, 18, 3⟩, ⟨3, 18, 3⟩, ⟨4, 18, 5⟩, ⟨6, 18, 3⟩, ⟨7, 18, 3⟩]⟩,
  ⟨34, [0, 4], [⟨1, 17, 5⟩, ⟨2, 17, 3⟩, ⟨3, 17, 3⟩, ⟨5, 17, 5⟩, ⟨6, 17, 3⟩, ⟨7, 17, 3⟩]⟩,
  ⟨35, [0, 3], [⟨1, 6, 17⟩, ⟨2, 6, 17⟩, ⟨4, 6, 3⟩, ⟨5, 6, 3⟩, ⟨6, 6, 3⟩, ⟨7, 6, 3⟩]⟩,
  ⟨36, [0, 2], [⟨1, 5, 17⟩, ⟨3, 5, 17⟩, ⟨4, 5, 3⟩, ⟨5, 5, 3⟩, ⟨6, 5, 3⟩, ⟨7, 5, 3⟩]⟩,
  ⟨37, [0, 1], [⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨38, [0], [⟨1, 6, 17⟩, ⟨2, 6, 17⟩, ⟨3, 18, 3⟩, ⟨4, 6, 3⟩, ⟨5, 6, 3⟩, ⟨6, 6, 3⟩, ⟨7, 6, 3⟩]⟩,
  ⟨39, [0], [⟨1, 6, 17⟩, ⟨2, 6, 17⟩, ⟨3, 17, 3⟩, ⟨4, 6, 3⟩, ⟨5, 6, 3⟩, ⟨6, 6, 3⟩, ⟨7, 6, 3⟩]⟩,
  ⟨40, [0], [⟨1, 5, 17⟩, ⟨2, 18, 3⟩, ⟨3, 5, 17⟩, ⟨4, 5, 3⟩, ⟨5, 5, 3⟩, ⟨6, 5, 3⟩, ⟨7, 5, 3⟩]⟩,
  ⟨41, [0], [⟨1, 5, 17⟩, ⟨2, 17, 3⟩, ⟨3, 5, 17⟩, ⟨4, 5, 3⟩, ⟨5, 5, 3⟩, ⟨6, 5, 3⟩, ⟨7, 5, 3⟩]⟩,
  ⟨42, [0], [⟨1, 20, 5⟩, ⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨43, [0], [⟨1, 17, 5⟩, ⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨44, [0], [⟨1, 5, 17⟩, ⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨45, [0], [⟨1, 5, 17⟩, ⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨46, [0], [⟨1, 1, 5⟩, ⟨2, 1, 3⟩, ⟨3, 1, 3⟩, ⟨4, 1, 3⟩, ⟨5, 1, 3⟩, ⟨6, 1, 3⟩, ⟨7, 1, 3⟩]⟩]

theorem regularHead27_checked : regularHead27.check regularRows 27 = true := by
  decide +kernel

def regularHead28 : HeadCertificate 47 := .low [(1, 6), (1, 96), (4, 6)]

theorem regularHead28_checked : regularHead28.check regularRows 28 = true := by
  decide +kernel

def regularHead29 : HeadCertificate 47 := .low [(1, 5), (1, 80), (4, 5)]

theorem regularHead29_checked : regularHead29.check regularRows 29 = true := by
  decide +kernel

def regularHead30 : HeadCertificate 47 := .low [(2, 3), (2, 48), (4, 3)]

theorem regularHead30_checked : regularHead30.check regularRows 30 = true := by
  decide +kernel

def regularHead31 : HeadCertificate 47 := .low [(1, 23), (1, 66), (2, 23)]

theorem regularHead31_checked : regularHead31.check regularRows 31 = true := by
  decide +kernel

def regularHead32 : HeadCertificate 47 := .low [(1, 20), (1, 65), (2, 20)]

theorem regularHead32_checked : regularHead32.check regularRows 32 = true := by
  decide +kernel

def regularHead33 : HeadCertificate 47 := .low [(1, 18), (1, 71), (2, 18)]

theorem regularHead33_checked : regularHead33.check regularRows 33 = true := by
  decide +kernel

def regularHead34 : HeadCertificate 47 := .low [(1, 17), (1, 68), (2, 17)]

theorem regularHead34_checked : regularHead34.check regularRows 34 = true := by
  decide +kernel

def regularHead35 : HeadCertificate 47 := .low [(1, 6), (1, 83), (4, 6)]

theorem regularHead35_checked : regularHead35.check regularRows 35 = true := by
  decide +kernel

def regularHead36 : HeadCertificate 47 := .low [(1, 5), (1, 80), (4, 5)]

theorem regularHead36_checked : regularHead36.check regularRows 36 = true := by
  decide +kernel

def regularHead37 : HeadCertificate 47 := .low [(1, 85), (2, 3), (4, 3)]

theorem regularHead37_checked : regularHead37.check regularRows 37 = true := by
  decide +kernel

def regularHead38 : HeadCertificate 47 := .low [(1, 6), (1, 18), (1, 65), (2, 18)]

theorem regularHead38_checked : regularHead38.check regularRows 38 = true := by
  decide +kernel

def regularHead39 : HeadCertificate 47 := .low [(1, 6), (1, 17), (1, 66), (2, 17)]

theorem regularHead39_checked : regularHead39.check regularRows 39 = true := by
  decide +kernel

def regularHead40 : HeadCertificate 47 := .low [(1, 5), (1, 18), (1, 66), (2, 18)]

theorem regularHead40_checked : regularHead40.check regularRows 40 = true := by
  decide +kernel

def regularHead41 : HeadCertificate 47 := .low [(1, 5), (1, 17), (1, 65), (2, 17)]

theorem regularHead41_checked : regularHead41.check regularRows 41 = true := by
  decide +kernel

def regularHead42 : HeadCertificate 47 := .low [(1, 20), (1, 65), (2, 3), (2, 20)]

theorem regularHead42_checked : regularHead42.check regularRows 42 = true := by
  decide +kernel

def regularHead43 : HeadCertificate 47 := .low [(1, 17), (1, 68), (2, 3), (2, 17)]

theorem regularHead43_checked : regularHead43.check regularRows 43 = true := by
  decide +kernel

def regularHead44 : HeadCertificate 47 := .low [(1, 5), (1, 80), (4, 3), (4, 5)]

theorem regularHead44_checked : regularHead44.check regularRows 44 = true := by
  decide +kernel

def regularHead45 : HeadCertificate 47 := .high [15, 51, 85] [
  ⟨46, [0], [⟨1, 1, 85⟩, ⟨2, 1, 51⟩, ⟨3, 1, 51⟩, ⟨4, 1, 15⟩, ⟨5, 1, 15⟩, ⟨6, 1, 15⟩, ⟨7, 1, 15⟩]⟩]

theorem regularHead45_checked : regularHead45.check regularRows 45 = true := by
  decide +kernel

def regularHead46 : HeadCertificate 47 := .low [(1, 1), (1, 4), (1, 16), (1, 64), (2, 1), (2, 16), (4, 1)]

theorem regularHead46_checked : regularHead46.check regularRows 46 = true := by
  decide +kernel

def regularHeads : Fin 47 → HeadCertificate 47 := ![
  regularHead0,
  regularHead1,
  regularHead2,
  regularHead3,
  regularHead4,
  regularHead5,
  regularHead6,
  regularHead7,
  regularHead8,
  regularHead9,
  regularHead10,
  regularHead11,
  regularHead12,
  regularHead13,
  regularHead14,
  regularHead15,
  regularHead16,
  regularHead17,
  regularHead18,
  regularHead19,
  regularHead20,
  regularHead21,
  regularHead22,
  regularHead23,
  regularHead24,
  regularHead25,
  regularHead26,
  regularHead27,
  regularHead28,
  regularHead29,
  regularHead30,
  regularHead31,
  regularHead32,
  regularHead33,
  regularHead34,
  regularHead35,
  regularHead36,
  regularHead37,
  regularHead38,
  regularHead39,
  regularHead40,
  regularHead41,
  regularHead42,
  regularHead43,
  regularHead44,
  regularHead45,
  regularHead46]

theorem regularHeads_checked : ∀ i, (regularHeads i).check regularRows i = true := by
  intro i
  fin_cases i
  · exact regularHead0_checked
  · exact regularHead1_checked
  · exact regularHead2_checked
  · exact regularHead3_checked
  · exact regularHead4_checked
  · exact regularHead5_checked
  · exact regularHead6_checked
  · exact regularHead7_checked
  · exact regularHead8_checked
  · exact regularHead9_checked
  · exact regularHead10_checked
  · exact regularHead11_checked
  · exact regularHead12_checked
  · exact regularHead13_checked
  · exact regularHead14_checked
  · exact regularHead15_checked
  · exact regularHead16_checked
  · exact regularHead17_checked
  · exact regularHead18_checked
  · exact regularHead19_checked
  · exact regularHead20_checked
  · exact regularHead21_checked
  · exact regularHead22_checked
  · exact regularHead23_checked
  · exact regularHead24_checked
  · exact regularHead25_checked
  · exact regularHead26_checked
  · exact regularHead27_checked
  · exact regularHead28_checked
  · exact regularHead29_checked
  · exact regularHead30_checked
  · exact regularHead31_checked
  · exact regularHead32_checked
  · exact regularHead33_checked
  · exact regularHead34_checked
  · exact regularHead35_checked
  · exact regularHead36_checked
  · exact regularHead37_checked
  · exact regularHead38_checked
  · exact regularHead39_checked
  · exact regularHead40_checked
  · exact regularHead41_checked
  · exact regularHead42_checked
  · exact regularHead43_checked
  · exact regularHead44_checked
  · exact regularHead45_checked
  · exact regularHead46_checked

end Erdos1162.ElementaryEightModule

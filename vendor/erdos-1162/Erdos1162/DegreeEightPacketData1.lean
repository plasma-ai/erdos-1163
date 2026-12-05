module

public import Erdos1162.DegreeEightPacketProperData

/-!
# Degree-eight packet blocks 10 to 19

Data for the degree-eight packet certificate: the quotient blocks `degreeEightPacketBlock10` to
`degreeEightPacketBlock19`, each for one transitive section mask, with kernel checks
`degreeEightPacketBlock10_checked` to `degreeEightPacketBlock19_checked` of
`check sylowProperPacket`. `DegreeEightPacketData` collects all blocks.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

def degreeEightPacketBlock10 : DegreeEightQuotientBlock :=
  ⟨⟨1370766370730566338989111034758825985, 1370766370730566338989111034758825985, 1, [⟨11⟩, ⟨46⟩, ⟨120⟩], [⟨11⟩, ⟨46⟩, ⟨120⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock10_checked : degreeEightPacketBlock10.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock11 : DegreeEightQuotientBlock :=
  ⟨⟨1370928719139380612372800598765471745, 1370928719139380612372800598765471745, 1329227995784915872903807060280344577, [⟨11⟩, ⟨46⟩, ⟨96⟩, ⟨24⟩], [⟨11⟩, ⟨46⟩, ⟨96⟩, ⟨24⟩]⟩, [
    (1, .top 1329227995862287125359213696205717505),
    (16777217, .nonnormal ⟨11⟩ ⟨24⟩),
    (79228162514264337593543950337, .nonnormal ⟨11⟩ ⟨96⟩)]⟩

theorem degreeEightPacketBlock11_checked : degreeEightPacketBlock11.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock12 : DegreeEightQuotientBlock :=
  ⟨⟨1371101031726976075570015147876419585, 1371101031726976075570015147876419585, 1329227995862287125359213696205717505, [⟨11⟩, ⟨34⟩, ⟨108⟩, ⟨20⟩], [⟨11⟩, ⟨34⟩, ⟨108⟩, ⟨20⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (1048577, .nonnormal ⟨34⟩ ⟨20⟩),
    (17179869185, .nonnormal ⟨20⟩ ⟨34⟩),
    (1237940039285380274899124225, .nonnormal ⟨20⟩ ⟨90⟩),
    (324518553658426726783156020576257, .nonnormal ⟨34⟩ ⟨108⟩),
    (1329227995784915872903807060280344577, .top 1329227995862287125359213696205717505),
    (1329227995784925317637335749524193281, .nonnormal ⟨20⟩ ⟨49⟩),
    (1329227997022855912189187352359337985, .nonnormal ⟨11⟩ ⟨34⟩),
    (1329238136989717698739019036053471233, .nonnormal ⟨20⟩ ⟨31⟩),
    (1329552514338574299630590216301969409, .nonnormal ⟨11⟩ ⟨20⟩)]⟩

theorem degreeEightPacketBlock12_checked : degreeEightPacketBlock12.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock13 : DegreeEightQuotientBlock :=
  ⟨⟨1412477155984005239706082888122896385, 1412477155984005239706082888122896385, 1329227995862287125359213696205717505, [⟨19⟩, ⟨46⟩, ⟨116⟩, ⟨12⟩], [⟨19⟩, ⟨46⟩, ⟨116⟩, ⟨12⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (4097, .nonnormal ⟨46⟩ ⟨12⟩),
    (288230376151711745, .nonnormal ⟨12⟩ ⟨58⟩),
    (73786976294838206465, .nonnormal ⟨12⟩ ⟨66⟩),
    (83076749736557242056487941267521537, .nonnormal ⟨46⟩ ⟨116⟩),
    (1329227995784915872903807060280344577, .top 1329227995862287125359213696205717505),
    (1329227995784915946979013731270262785, .nonnormal ⟨19⟩ ⟨58⟩),
    (1329227995784925317637335749524193281, .nonnormal ⟨12⟩ ⟨49⟩),
    (1329238136989717698739019036053471233, .nonnormal ⟨12⟩ ⟨31⟩),
    (1412304745521473114960295001547870209, .nonnormal ⟨19⟩ ⟨12⟩)]⟩

theorem degreeEightPacketBlock13_checked : degreeEightPacketBlock13.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock14 : DegreeEightQuotientBlock :=
  ⟨⟨1412953942478099920762061462425309185, 1412953942478099920762061462425309185, 1329227995785218104376725116083503105, [⟨21⟩, ⟨34⟩, ⟨116⟩, ⟨12⟩], [⟨21⟩, ⟨34⟩, ⟨116⟩, ⟨12⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (4097, .nonnormal ⟨34⟩ ⟨12⟩),
    (17179869185, .nonnormal ⟨12⟩ ⟨34⟩),
    (1237940039285380274899124225, .nonnormal ⟨12⟩ ⟨90⟩),
    (83076749736557242056487941267521537, .nonnormal ⟨34⟩ ⟨116⟩),
    (1329227995784915872903807060280344577, .top 1329227995785218104376725116083503105),
    (1329227995939658377814620332131090433, .nonnormal ⟨12⟩ ⟨47⟩),
    (1329227997022855912189187352359337985, .nonnormal ⟨21⟩ ⟨34⟩),
    (1329228154241240901432482247401799681, .nonnormal ⟨12⟩ ⟨25⟩),
    (1412304745521473114960295001547870209, .nonnormal ⟨21⟩ ⟨12⟩)]⟩

theorem degreeEightPacketBlock14_checked : degreeEightPacketBlock14.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock15 : DegreeEightQuotientBlock :=
  ⟨⟨1495381497734212667060461582776541185, 1495381497734212667060461582776541185, 1, [⟨13⟩, ⟨54⟩, ⟨120⟩], [⟨13⟩, ⟨54⟩, ⟨120⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock15_checked : degreeEightPacketBlock15.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock16 : DegreeEightQuotientBlock :=
  ⟨⟨1495706174898938701301939868760285185, 1495706174898938701301939868760285185, 1329227995785218104376725116083503105, [⟨13⟩, ⟨54⟩, ⟨108⟩, ⟨20⟩], [⟨13⟩, ⟨54⟩, ⟨108⟩, ⟨20⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (1048577, .nonnormal ⟨54⟩ ⟨20⟩),
    (288230376151711745, .nonnormal ⟨20⟩ ⟨58⟩),
    (73786976294838206465, .nonnormal ⟨20⟩ ⟨66⟩),
    (324518553658426726783156020576257, .nonnormal ⟨54⟩ ⟨108⟩),
    (1329227995784915872903807060280344577, .top 1329227995785218104376725116083503105),
    (1329227995784915946979013731270262785, .nonnormal ⟨13⟩ ⟨58⟩),
    (1329227995939658377814620332131090433, .nonnormal ⟨20⟩ ⟨47⟩),
    (1329228154241240901432482247401799681, .nonnormal ⟨20⟩ ⟨25⟩),
    (1329552514338574299630590216301969409, .nonnormal ⟨13⟩ ⟨20⟩)]⟩

theorem degreeEightPacketBlock16_checked : degreeEightPacketBlock16.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock17 : DegreeEightQuotientBlock :=
  ⟨⟨1496030614147063435384185466285727745, 1496030614147063435384185466285727745, 1329227995784915872903807060280344577, [⟨13⟩, ⟨46⟩, ⟨96⟩, ⟨24⟩], [⟨13⟩, ⟨46⟩, ⟨96⟩, ⟨24⟩]⟩, [
    (1, .top 1329227995785218104376725116083503105),
    (16777217, .nonnormal ⟨13⟩ ⟨24⟩),
    (79228162514264337593543950337, .nonnormal ⟨13⟩ ⟨96⟩)]⟩

theorem degreeEightPacketBlock17_checked : degreeEightPacketBlock17.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock18 : DegreeEightQuotientBlock :=
  ⟨⟨3987683987355654313130175348250509315, 3987683987355654313130175348250509315, 1329227995784915872903807060280344577, [⟨54⟩, ⟨120⟩, ⟨1⟩], [⟨54⟩, ⟨120⟩, ⟨1⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577),
    (3, .nonnormal ⟨54⟩ ⟨1⟩),
    (36028797018963969, .nonnormal ⟨1⟩ ⟨55⟩),
    (604462909807314587353089, .nonnormal ⟨1⟩ ⟨79⟩),
    (2658455991569831745807614120560689153, .nonnormal ⟨54⟩ ⟨121⟩)]⟩

theorem degreeEightPacketBlock18_checked : degreeEightPacketBlock18.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock19 : DegreeEightQuotientBlock :=
  ⟨⟨3987683987586861376077641088617152515, 3987683987586861376077641088617152515, 1, [⟨46⟩, ⟨120⟩, ⟨1⟩], [⟨46⟩, ⟨120⟩, ⟨1⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock19_checked : degreeEightPacketBlock19.check sylowProperPacket = true := by
  decide +kernel

end Erdos1162.TreeSylowEight

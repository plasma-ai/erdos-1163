module

public import Erdos1162.DegreeEightPacketProperData

/-!
# Degree-eight packet blocks 0 to 9

Data for the degree-eight packet certificate: the quotient blocks `degreeEightPacketBlock0` to
`degreeEightPacketBlock9`, each for one transitive section mask, with kernel checks
`degreeEightPacketBlock0_checked` to `degreeEightPacketBlock9_checked` of `check sylowProperPacket`.
`DegreeEightPacketData` collects all blocks.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

def degreeEightPacketBlock0 : DegreeEightQuotientBlock :=
  ⟨⟨1329228154319216616833724994933489665, 1329228154319216616833724994933489665, 1, [⟨25⟩, ⟨79⟩, ⟨55⟩], [⟨25⟩, ⟨79⟩, ⟨55⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock0_checked : degreeEightPacketBlock0.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock1 : DegreeEightQuotientBlock :=
  ⟨⟨1329228154396285637816213575055704065, 1329228154396285637816213575055704065, 1329227995784915872903807060280344577, [⟨47⟩, ⟨25⟩, ⟨120⟩], [⟨47⟩, ⟨25⟩, ⟨120⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577)]⟩

theorem degreeEightPacketBlock1_checked : degreeEightPacketBlock1.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock2 : DegreeEightQuotientBlock :=
  ⟨⟨1329233066390339100406480617145892865, 1329233066390339100406480617145892865, 1, [⟨55⟩, ⟨41⟩, ⟨30⟩], [⟨55⟩, ⟨41⟩, ⟨30⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock2_checked : degreeEightPacketBlock2.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock3 : DegreeEightQuotientBlock :=
  ⟨⟨1329233066397139308114797905559158785, 1329233066397139308114797905559158785, 1, [⟨53⟩, ⟨43⟩, ⟨30⟩], [⟨53⟩, ⟨43⟩, ⟨30⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock3_checked : degreeEightPacketBlock3.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock4 : DegreeEightQuotientBlock :=
  ⟨⟨1329233066426040190983231123104989185, 1329233066426040190983231123104989185, 1, [⟨45⟩, ⟨102⟩, ⟨30⟩], [⟨45⟩, ⟨102⟩, ⟨30⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock4_checked : degreeEightPacketBlock4.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock5 : DegreeEightQuotientBlock :=
  ⟨⟨1329233066542068735465755009261502465, 1329233066542068735465755009261502465, 1, [⟨47⟩, ⟨102⟩, ⟨30⟩], [⟨47⟩, ⟨102⟩, ⟨30⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock5_checked : degreeEightPacketBlock5.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock6 : DegreeEightQuotientBlock :=
  ⟨⟨1329238136992437781851168549229297665, 1329238136992437781851168549229297665, 1, [⟨31⟩, ⟨81⟩, ⟨41⟩], [⟨31⟩, ⟨81⟩, ⟨41⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock6_checked : degreeEightPacketBlock6.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock7 : DegreeEightQuotientBlock :=
  ⟨⟨1329238137067098395927954361222692865, 1329238137067098395927954361222692865, 1329227995784915872903807060280344577, [⟨46⟩, ⟨31⟩, ⟨120⟩], [⟨46⟩, ⟨31⟩, ⟨120⟩]⟩, [
    (1, .top 1329227995784915872903807060280344577)]⟩

theorem degreeEightPacketBlock7_checked : degreeEightPacketBlock7.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock8 : DegreeEightQuotientBlock :=
  ⟨⟨1329390265042636653005647610848477185, 1329390265042636653005647610848477185, 1, [⟨19⟩, ⟨46⟩, ⟨120⟩], [⟨19⟩, ⟨46⟩, ⟨120⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock8_checked : degreeEightPacketBlock8.check sylowProperPacket = true := by
  decide +kernel

def degreeEightPacketBlock9 : DegreeEightQuotientBlock :=
  ⟨⟨1329877032892535105980704770106589185, 1329877032892535105980704770106589185, 1, [⟨21⟩, ⟨54⟩, ⟨120⟩], [⟨21⟩, ⟨54⟩, ⟨120⟩]⟩, [
    ]⟩

theorem degreeEightPacketBlock9_checked : degreeEightPacketBlock9.check sylowProperPacket = true := by
  decide +kernel

end Erdos1162.TreeSylowEight

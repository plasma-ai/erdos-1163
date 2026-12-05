module

public import Erdos1162.DegreeEightPacketData0
public import Erdos1162.DegreeEightPacketData1
public import Erdos1162.DegreeEightPacketData2
public import Erdos1162.DegreeEightPacketData3
public import Erdos1162.DegreeEightPacketData4
public import Erdos1162.DegreeEightPacketData5
public import Erdos1162.DegreeEightPacketData6
public import Erdos1162.DegreeEightPacketData7
public import Erdos1162.DegreeEightPacketData8

/-!
# Assembled packet blocks for degree-eight quotients

`degreeEightPacketBlocks` collects the 85 quotient blocks, each with a proof that it passes the
check against `sylowProperPacket`. The list of their ambient masks is exactly
`transitiveSectionMasks` (`degreeEightPacketBlockMasks`), giving the census coverage used for the
packet bound on nonabelian quotients.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

def degreeEightPacketBlocks : List {b : DegreeEightQuotientBlock // b.check sylowProperPacket = true} :=
  [⟨degreeEightPacketBlock0,degreeEightPacketBlock0_checked⟩,
   ⟨degreeEightPacketBlock1,degreeEightPacketBlock1_checked⟩,
   ⟨degreeEightPacketBlock2,degreeEightPacketBlock2_checked⟩,
   ⟨degreeEightPacketBlock3,degreeEightPacketBlock3_checked⟩,
   ⟨degreeEightPacketBlock4,degreeEightPacketBlock4_checked⟩,
   ⟨degreeEightPacketBlock5,degreeEightPacketBlock5_checked⟩,
   ⟨degreeEightPacketBlock6,degreeEightPacketBlock6_checked⟩,
   ⟨degreeEightPacketBlock7,degreeEightPacketBlock7_checked⟩,
   ⟨degreeEightPacketBlock8,degreeEightPacketBlock8_checked⟩,
   ⟨degreeEightPacketBlock9,degreeEightPacketBlock9_checked⟩,
   ⟨degreeEightPacketBlock10,degreeEightPacketBlock10_checked⟩,
   ⟨degreeEightPacketBlock11,degreeEightPacketBlock11_checked⟩,
   ⟨degreeEightPacketBlock12,degreeEightPacketBlock12_checked⟩,
   ⟨degreeEightPacketBlock13,degreeEightPacketBlock13_checked⟩,
   ⟨degreeEightPacketBlock14,degreeEightPacketBlock14_checked⟩,
   ⟨degreeEightPacketBlock15,degreeEightPacketBlock15_checked⟩,
   ⟨degreeEightPacketBlock16,degreeEightPacketBlock16_checked⟩,
   ⟨degreeEightPacketBlock17,degreeEightPacketBlock17_checked⟩,
   ⟨degreeEightPacketBlock18,degreeEightPacketBlock18_checked⟩,
   ⟨degreeEightPacketBlock19,degreeEightPacketBlock19_checked⟩,
   ⟨degreeEightPacketBlock20,degreeEightPacketBlock20_checked⟩,
   ⟨degreeEightPacketBlock21,degreeEightPacketBlock21_checked⟩,
   ⟨degreeEightPacketBlock22,degreeEightPacketBlock22_checked⟩,
   ⟨degreeEightPacketBlock23,degreeEightPacketBlock23_checked⟩,
   ⟨degreeEightPacketBlock24,degreeEightPacketBlock24_checked⟩,
   ⟨degreeEightPacketBlock25,degreeEightPacketBlock25_checked⟩,
   ⟨degreeEightPacketBlock26,degreeEightPacketBlock26_checked⟩,
   ⟨degreeEightPacketBlock27,degreeEightPacketBlock27_checked⟩,
   ⟨degreeEightPacketBlock28,degreeEightPacketBlock28_checked⟩,
   ⟨degreeEightPacketBlock29,degreeEightPacketBlock29_checked⟩,
   ⟨degreeEightPacketBlock30,degreeEightPacketBlock30_checked⟩,
   ⟨degreeEightPacketBlock31,degreeEightPacketBlock31_checked⟩,
   ⟨degreeEightPacketBlock32,degreeEightPacketBlock32_checked⟩,
   ⟨degreeEightPacketBlock33,degreeEightPacketBlock33_checked⟩,
   ⟨degreeEightPacketBlock34,degreeEightPacketBlock34_checked⟩,
   ⟨degreeEightPacketBlock35,degreeEightPacketBlock35_checked⟩,
   ⟨degreeEightPacketBlock36,degreeEightPacketBlock36_checked⟩,
   ⟨degreeEightPacketBlock37,degreeEightPacketBlock37_checked⟩,
   ⟨degreeEightPacketBlock38,degreeEightPacketBlock38_checked⟩,
   ⟨degreeEightPacketBlock39,degreeEightPacketBlock39_checked⟩,
   ⟨degreeEightPacketBlock40,degreeEightPacketBlock40_checked⟩,
   ⟨degreeEightPacketBlock41,degreeEightPacketBlock41_checked⟩,
   ⟨degreeEightPacketBlock42,degreeEightPacketBlock42_checked⟩,
   ⟨degreeEightPacketBlock43,degreeEightPacketBlock43_checked⟩,
   ⟨degreeEightPacketBlock44,degreeEightPacketBlock44_checked⟩,
   ⟨degreeEightPacketBlock45,degreeEightPacketBlock45_checked⟩,
   ⟨degreeEightPacketBlock46,degreeEightPacketBlock46_checked⟩,
   ⟨degreeEightPacketBlock47,degreeEightPacketBlock47_checked⟩,
   ⟨degreeEightPacketBlock48,degreeEightPacketBlock48_checked⟩,
   ⟨degreeEightPacketBlock49,degreeEightPacketBlock49_checked⟩,
   ⟨degreeEightPacketBlock50,degreeEightPacketBlock50_checked⟩,
   ⟨degreeEightPacketBlock51,degreeEightPacketBlock51_checked⟩,
   ⟨degreeEightPacketBlock52,degreeEightPacketBlock52_checked⟩,
   ⟨degreeEightPacketBlock53,degreeEightPacketBlock53_checked⟩,
   ⟨degreeEightPacketBlock54,degreeEightPacketBlock54_checked⟩,
   ⟨degreeEightPacketBlock55,degreeEightPacketBlock55_checked⟩,
   ⟨degreeEightPacketBlock56,degreeEightPacketBlock56_checked⟩,
   ⟨degreeEightPacketBlock57,degreeEightPacketBlock57_checked⟩,
   ⟨degreeEightPacketBlock58,degreeEightPacketBlock58_checked⟩,
   ⟨degreeEightPacketBlock59,degreeEightPacketBlock59_checked⟩,
   ⟨degreeEightPacketBlock60,degreeEightPacketBlock60_checked⟩,
   ⟨degreeEightPacketBlock61,degreeEightPacketBlock61_checked⟩,
   ⟨degreeEightPacketBlock62,degreeEightPacketBlock62_checked⟩,
   ⟨degreeEightPacketBlock63,degreeEightPacketBlock63_checked⟩,
   ⟨degreeEightPacketBlock64,degreeEightPacketBlock64_checked⟩,
   ⟨degreeEightPacketBlock65,degreeEightPacketBlock65_checked⟩,
   ⟨degreeEightPacketBlock66,degreeEightPacketBlock66_checked⟩,
   ⟨degreeEightPacketBlock67,degreeEightPacketBlock67_checked⟩,
   ⟨degreeEightPacketBlock68,degreeEightPacketBlock68_checked⟩,
   ⟨degreeEightPacketBlock69,degreeEightPacketBlock69_checked⟩,
   ⟨degreeEightPacketBlock70,degreeEightPacketBlock70_checked⟩,
   ⟨degreeEightPacketBlock71,degreeEightPacketBlock71_checked⟩,
   ⟨degreeEightPacketBlock72,degreeEightPacketBlock72_checked⟩,
   ⟨degreeEightPacketBlock73,degreeEightPacketBlock73_checked⟩,
   ⟨degreeEightPacketBlock74,degreeEightPacketBlock74_checked⟩,
   ⟨degreeEightPacketBlock75,degreeEightPacketBlock75_checked⟩,
   ⟨degreeEightPacketBlock76,degreeEightPacketBlock76_checked⟩,
   ⟨degreeEightPacketBlock77,degreeEightPacketBlock77_checked⟩,
   ⟨degreeEightPacketBlock78,degreeEightPacketBlock78_checked⟩,
   ⟨degreeEightPacketBlock79,degreeEightPacketBlock79_checked⟩,
   ⟨degreeEightPacketBlock80,degreeEightPacketBlock80_checked⟩,
   ⟨degreeEightPacketBlock81,degreeEightPacketBlock81_checked⟩,
   ⟨degreeEightPacketBlock82,degreeEightPacketBlock82_checked⟩,
   ⟨degreeEightPacketBlock83,degreeEightPacketBlock83_checked⟩,
   ⟨degreeEightPacketBlock84,degreeEightPacketBlock84_checked⟩]

theorem degreeEightPacketBlockMasks :
    degreeEightPacketBlocks.map (fun b => b.val.blueprint.ambient) = transitiveSectionMasks := by
  decide +kernel

end Erdos1162.TreeSylowEight

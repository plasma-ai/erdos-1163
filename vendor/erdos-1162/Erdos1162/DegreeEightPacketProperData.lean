module

public import Erdos1162.DegreeEightPacketCheck

/-!
# Proper packet for the full binary-tree group

Data: the single proper packet `sylowProperPacket`, whose ambient mask is the whole binary-tree
group of degree eight and whose denominator is trivial, with its kernel check
`sylowProperPacket_checked`. The degree-eight quotient blocks use it for their proper outcome.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

def sylowProperPacket : ProperPacket :=
  ⟨⟨340282366920938463463374607431768211455, 86399824875928982298044107264706478145, 1329228075013078387168144653841072129, [⟨8⟩, ⟨40⟩, ⟨24⟩, ⟨120⟩, ⟨2⟩, ⟨6⟩, ⟨1⟩], [⟨40⟩, ⟨96⟩, ⟨24⟩, ⟨6⟩]⟩, 1, 1329228075013078387168144653841072129⟩

theorem sylowProperPacket_checked : sylowProperPacket.check = true := by
  decide +kernel

end Erdos1162.TreeSylowEight

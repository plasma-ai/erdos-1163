module

public import Erdos1162.FastMaskData

/-!
# Layer 0 certificate of the fast subgroup mask census

Gives the single certified row `fastRow0_0` for the trivial subgroup (mask `1`) of the binary-tree
group `Element`, listing its index-two children, all of which lie in `fastMasks1`. `fastRows0_masks`
matches the row with `fastMasks0`, and `fastRows0_checks` verifies `FastRow.checked` by computation.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def fastRow0_0 : FastRow := ⟨1, [⟨0⟩], [(⟨1⟩, 3), (⟨2⟩, 5), (⟨4⟩, 17), (⟨6⟩, 65), (⟨7⟩, 129), (⟨8⟩, 257), (⟨12⟩, 4097), (⟨16⟩, 65537), (⟨20⟩, 1048577), (⟨24⟩, 16777217), (⟨26⟩, 67108865), (⟨28⟩, 268435457), (⟨30⟩, 1073741825), (⟨32⟩, 4294967297), (⟨34⟩, 17179869185), (⟨40⟩, 1099511627777), (⟨41⟩, 2199023255553), (⟨48⟩, 281474976710657), (⟨55⟩, 36028797018963969), (⟨56⟩, 72057594037927937), (⟨58⟩, 288230376151711745), (⟨64⟩, 18446744073709551617), (⟨66⟩, 73786976294838206465), (⟨72⟩, 4722366482869645213697), (⟨79⟩, 604462909807314587353089), (⟨80⟩, 1208925819614629174706177), (⟨81⟩, 2417851639229258349412353), (⟨88⟩, 309485009821345068724781057), (⟨90⟩, 1237940039285380274899124225), (⟨96⟩, 79228162514264337593543950337), (⟨98⟩, 316912650057057350374175801345), (⟨100⟩, 1267650600228229401496703205377), (⟨102⟩, 5070602400912917605986812821505), (⟨104⟩, 20282409603651670423947251286017), (⟨108⟩, 324518553658426726783156020576257), (⟨112⟩, 5192296858534827628530496329220097), (⟨116⟩, 83076749736557242056487941267521537), (⟨120⟩, 1329227995784915872903807060280344577), (⟨121⟩, 2658455991569831745807614120560689153), (⟨122⟩, 5316911983139663491615228241121378305), (⟨124⟩, 21267647932558653966460912964485513217), (⟨126⟩, 85070591730234615865843651857942052865), (⟨127⟩, 170141183460469231731687303715884105729)]⟩

theorem fastRow0_0_checked : fastRow0_0.checked ∧
    ∀ entry ∈ fastRow0_0.extensions, entry.2 ∈ fastMasks1 := by
  decide +kernel

def fastRows0 : List FastRow := [
  fastRow0_0]

theorem fastRows0_masks : fastRows0.map FastRow.mask = fastMasks0 := rfl

theorem fastRows0_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows0 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow0_0_checked.1, fun e he => fastMasks1_subset (fastRow0_0_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight

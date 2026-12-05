module

public import Erdos1162.FastMaskData

/-!
# Layer 7 certificate of the fast subgroup mask census

Gives the single certified row `fastRow7_0` for the full mask of the binary-tree group `Element` of
order 128. `fastRows7_masks` matches the row with `fastMasks7`, and `fastRows7_checks` verifies
`FastRow.checked` by computation.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def fastRow7_0 : FastRow := ⟨340282366920938463463374607431768211455, [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩, ⟨10⟩, ⟨11⟩, ⟨12⟩, ⟨13⟩, ⟨14⟩, ⟨15⟩, ⟨16⟩, ⟨17⟩, ⟨18⟩, ⟨19⟩, ⟨20⟩, ⟨21⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩, ⟨25⟩, ⟨26⟩, ⟨27⟩, ⟨28⟩, ⟨29⟩, ⟨30⟩, ⟨31⟩, ⟨32⟩, ⟨33⟩, ⟨34⟩, ⟨35⟩, ⟨36⟩, ⟨37⟩, ⟨38⟩, ⟨39⟩, ⟨40⟩, ⟨41⟩, ⟨42⟩, ⟨43⟩, ⟨44⟩, ⟨45⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨50⟩, ⟨51⟩, ⟨52⟩, ⟨53⟩, ⟨54⟩, ⟨55⟩, ⟨56⟩, ⟨57⟩, ⟨58⟩, ⟨59⟩, ⟨60⟩, ⟨61⟩, ⟨62⟩, ⟨63⟩, ⟨64⟩, ⟨65⟩, ⟨66⟩, ⟨67⟩, ⟨68⟩, ⟨69⟩, ⟨70⟩, ⟨71⟩, ⟨72⟩, ⟨73⟩, ⟨74⟩, ⟨75⟩, ⟨76⟩, ⟨77⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨82⟩, ⟨83⟩, ⟨84⟩, ⟨85⟩, ⟨86⟩, ⟨87⟩, ⟨88⟩, ⟨89⟩, ⟨90⟩, ⟨91⟩, ⟨92⟩, ⟨93⟩, ⟨94⟩, ⟨95⟩, ⟨96⟩, ⟨97⟩, ⟨98⟩, ⟨99⟩, ⟨100⟩, ⟨101⟩, ⟨102⟩, ⟨103⟩, ⟨104⟩, ⟨105⟩, ⟨106⟩, ⟨107⟩, ⟨108⟩, ⟨109⟩, ⟨110⟩, ⟨111⟩, ⟨112⟩, ⟨113⟩, ⟨114⟩, ⟨115⟩, ⟨116⟩, ⟨117⟩, ⟨118⟩, ⟨119⟩, ⟨120⟩, ⟨121⟩, ⟨122⟩, ⟨123⟩, ⟨124⟩, ⟨125⟩, ⟨126⟩, ⟨127⟩], []⟩

theorem fastRow7_0_checked : fastRow7_0.checked ∧
    ∀ entry ∈ fastRow7_0.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

def fastRows7 : List FastRow := [
  fastRow7_0]

theorem fastRows7_masks : fastRows7.map FastRow.mask = fastMasks7 := rfl

theorem fastRows7_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows7 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow7_0_checked.1, fun e he => fastMasks7_subset (fastRow7_0_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight

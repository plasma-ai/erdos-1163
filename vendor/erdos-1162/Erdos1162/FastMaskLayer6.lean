module

public import Erdos1162.FastMaskData

/-!
# Layer 6 certificates of the fast subgroup mask census

The list `fastRows6` contains 7 certified rows for the order-64 subgroups of the degree-eight
binary-tree group. Each row lists its members and its index-two extensions in `fastMasks7`.
`fastRows6_masks` identifies the row masks with `fastMasks6`, and `fastRows6_checks` verifies the
row checks and membership of all extension masks in the full census.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def fastRow6_0 : FastRow := ⟨113427455640312821154458202477256070485, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨8⟩, ⟨10⟩, ⟨12⟩, ⟨14⟩, ⟨16⟩, ⟨18⟩, ⟨20⟩, ⟨22⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨32⟩, ⟨34⟩, ⟨36⟩, ⟨38⟩, ⟨40⟩, ⟨42⟩, ⟨44⟩, ⟨46⟩, ⟨48⟩, ⟨50⟩, ⟨52⟩, ⟨54⟩, ⟨56⟩, ⟨58⟩, ⟨60⟩, ⟨62⟩, ⟨64⟩, ⟨66⟩, ⟨68⟩, ⟨70⟩, ⟨72⟩, ⟨74⟩, ⟨76⟩, ⟨78⟩, ⟨80⟩, ⟨82⟩, ⟨84⟩, ⟨86⟩, ⟨88⟩, ⟨90⟩, ⟨92⟩, ⟨94⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨104⟩, ⟨106⟩, ⟨108⟩, ⟨110⟩, ⟨112⟩, ⟨114⟩, ⟨116⟩, ⟨118⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨1⟩, 340282366920938463463374607431768211455)]⟩

theorem fastRow6_0_checked : fastRow6_0.checked ∧
    ∀ entry ∈ fastRow6_0.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

def fastRow6_1 : FastRow := ⟨113870524904410819303781803146819054165, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨9⟩, ⟨11⟩, ⟨13⟩, ⟨15⟩, ⟨17⟩, ⟨19⟩, ⟨21⟩, ⟨23⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨33⟩, ⟨35⟩, ⟨37⟩, ⟨39⟩, ⟨40⟩, ⟨42⟩, ⟨44⟩, ⟨46⟩, ⟨48⟩, ⟨50⟩, ⟨52⟩, ⟨54⟩, ⟨57⟩, ⟨59⟩, ⟨61⟩, ⟨63⟩, ⟨65⟩, ⟨67⟩, ⟨69⟩, ⟨71⟩, ⟨72⟩, ⟨74⟩, ⟨76⟩, ⟨78⟩, ⟨80⟩, ⟨82⟩, ⟨84⟩, ⟨86⟩, ⟨89⟩, ⟨91⟩, ⟨93⟩, ⟨95⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨105⟩, ⟨107⟩, ⟨109⟩, ⟨111⟩, ⟨113⟩, ⟨115⟩, ⟨117⟩, ⟨119⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨1⟩, 340282366920938463463374607431768211455)]⟩

theorem fastRow6_1_checked : fastRow6_1.checked ∧
    ∀ entry ∈ fastRow6_1.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

def fastRow6_2 : FastRow := ⟨140116268732151132014330720707198675305, [⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨8⟩, ⟨11⟩, ⟨13⟩, ⟨14⟩, ⟨16⟩, ⟨19⟩, ⟨21⟩, ⟨22⟩, ⟨24⟩, ⟨27⟩, ⟨29⟩, ⟨30⟩, ⟨32⟩, ⟨35⟩, ⟨37⟩, ⟨38⟩, ⟨40⟩, ⟨43⟩, ⟨45⟩, ⟨46⟩, ⟨48⟩, ⟨51⟩, ⟨53⟩, ⟨54⟩, ⟨56⟩, ⟨59⟩, ⟨61⟩, ⟨62⟩, ⟨64⟩, ⟨67⟩, ⟨69⟩, ⟨70⟩, ⟨72⟩, ⟨75⟩, ⟨77⟩, ⟨78⟩, ⟨80⟩, ⟨83⟩, ⟨85⟩, ⟨86⟩, ⟨88⟩, ⟨91⟩, ⟨93⟩, ⟨94⟩, ⟨96⟩, ⟨99⟩, ⟨101⟩, ⟨102⟩, ⟨104⟩, ⟨107⟩, ⟨109⟩, ⟨110⟩, ⟨112⟩, ⟨115⟩, ⟨117⟩, ⟨118⟩, ⟨120⟩, ⟨123⟩, ⟨125⟩, ⟨126⟩], [(⟨1⟩, 340282366920938463463374607431768211455)]⟩

theorem fastRow6_2_checked : fastRow6_2.checked ∧
    ∀ entry ∈ fastRow6_2.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

def fastRow6_3 : FastRow := ⟨140350834813144189858090274002849666665, [⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨9⟩, ⟨10⟩, ⟨12⟩, ⟨15⟩, ⟨17⟩, ⟨18⟩, ⟨20⟩, ⟨23⟩, ⟨24⟩, ⟨27⟩, ⟨29⟩, ⟨30⟩, ⟨33⟩, ⟨34⟩, ⟨36⟩, ⟨39⟩, ⟨40⟩, ⟨43⟩, ⟨45⟩, ⟨46⟩, ⟨48⟩, ⟨51⟩, ⟨53⟩, ⟨54⟩, ⟨57⟩, ⟨58⟩, ⟨60⟩, ⟨63⟩, ⟨65⟩, ⟨66⟩, ⟨68⟩, ⟨71⟩, ⟨72⟩, ⟨75⟩, ⟨77⟩, ⟨78⟩, ⟨80⟩, ⟨83⟩, ⟨85⟩, ⟨86⟩, ⟨89⟩, ⟨90⟩, ⟨92⟩, ⟨95⟩, ⟨96⟩, ⟨99⟩, ⟨101⟩, ⟨102⟩, ⟨105⟩, ⟨106⟩, ⟨108⟩, ⟨111⟩, ⟨113⟩, ⟨114⟩, ⟨116⟩, ⟨119⟩, ⟨120⟩, ⟨123⟩, ⟨125⟩, ⟨126⟩], [(⟨1⟩, 340282366920938463463374607431768211455)]⟩

theorem fastRow6_3_checked : fastRow6_3.checked ∧
    ∀ entry ∈ fastRow6_3.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

def fastRow6_4 : FastRow := ⟨259512229402444357352478392854987422915, [⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩, ⟨10⟩, ⟨11⟩, ⟨12⟩, ⟨13⟩, ⟨18⟩, ⟨19⟩, ⟨20⟩, ⟨21⟩, ⟨24⟩, ⟨25⟩, ⟨30⟩, ⟨31⟩, ⟨34⟩, ⟨35⟩, ⟨36⟩, ⟨37⟩, ⟨40⟩, ⟨41⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨54⟩, ⟨55⟩, ⟨58⟩, ⟨59⟩, ⟨60⟩, ⟨61⟩, ⟨66⟩, ⟨67⟩, ⟨68⟩, ⟨69⟩, ⟨72⟩, ⟨73⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨86⟩, ⟨87⟩, ⟨90⟩, ⟨91⟩, ⟨92⟩, ⟨93⟩, ⟨96⟩, ⟨97⟩, ⟨102⟩, ⟨103⟩, ⟨106⟩, ⟨107⟩, ⟨108⟩, ⟨109⟩, ⟨114⟩, ⟨115⟩, ⟨116⟩, ⟨117⟩, ⟨120⟩, ⟨121⟩, ⟨126⟩, ⟨127⟩], [(⟨2⟩, 340282366920938463463374607431768211455)]⟩

theorem fastRow6_4_checked : fastRow6_4.checked ∧
    ∀ entry ∈ fastRow6_4.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

def fastRow6_5 : FastRow := ⟨260215927645423530883757052741940396995, [⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩, ⟨14⟩, ⟨15⟩, ⟨16⟩, ⟨17⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩, ⟨25⟩, ⟨30⟩, ⟨31⟩, ⟨32⟩, ⟨33⟩, ⟨38⟩, ⟨39⟩, ⟨40⟩, ⟨41⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨54⟩, ⟨55⟩, ⟨56⟩, ⟨57⟩, ⟨62⟩, ⟨63⟩, ⟨64⟩, ⟨65⟩, ⟨70⟩, ⟨71⟩, ⟨72⟩, ⟨73⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨86⟩, ⟨87⟩, ⟨88⟩, ⟨89⟩, ⟨94⟩, ⟨95⟩, ⟨96⟩, ⟨97⟩, ⟨102⟩, ⟨103⟩, ⟨104⟩, ⟨105⟩, ⟨110⟩, ⟨111⟩, ⟨112⟩, ⟨113⟩, ⟨118⟩, ⟨119⟩, ⟨120⟩, ⟨121⟩, ⟨126⟩, ⟨127⟩], [(⟨2⟩, 340282366920938463463374607431768211455)]⟩

theorem fastRow6_5_checked : fastRow6_5.checked ∧
    ∀ entry ∈ fastRow6_5.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

def fastRow6_6 : FastRow := ⟨338953159128644469015403805423079260415, [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨24⟩, ⟨25⟩, ⟨26⟩, ⟨27⟩, ⟨28⟩, ⟨29⟩, ⟨30⟩, ⟨31⟩, ⟨40⟩, ⟨41⟩, ⟨42⟩, ⟨43⟩, ⟨44⟩, ⟨45⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨50⟩, ⟨51⟩, ⟨52⟩, ⟨53⟩, ⟨54⟩, ⟨55⟩, ⟨72⟩, ⟨73⟩, ⟨74⟩, ⟨75⟩, ⟨76⟩, ⟨77⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨82⟩, ⟨83⟩, ⟨84⟩, ⟨85⟩, ⟨86⟩, ⟨87⟩, ⟨96⟩, ⟨97⟩, ⟨98⟩, ⟨99⟩, ⟨100⟩, ⟨101⟩, ⟨102⟩, ⟨103⟩, ⟨120⟩, ⟨121⟩, ⟨122⟩, ⟨123⟩, ⟨124⟩, ⟨125⟩, ⟨126⟩, ⟨127⟩], [(⟨8⟩, 340282366920938463463374607431768211455)]⟩

theorem fastRow6_6_checked : fastRow6_6.checked ∧
    ∀ entry ∈ fastRow6_6.extensions, entry.2 ∈ fastMasks7 := by
  decide +kernel

def fastRows6 : List FastRow := [
  fastRow6_0,
  fastRow6_1,
  fastRow6_2,
  fastRow6_3,
  fastRow6_4,
  fastRow6_5,
  fastRow6_6]

theorem fastRows6_masks : fastRows6.map FastRow.mask = fastMasks6 := rfl

theorem fastRows6_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows6 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_0_checked.1, fun e he => fastMasks7_subset (fastRow6_0_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_1_checked.1, fun e he => fastMasks7_subset (fastRow6_1_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_2_checked.1, fun e he => fastMasks7_subset (fastRow6_2_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_3_checked.1, fun e he => fastMasks7_subset (fastRow6_3_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_4_checked.1, fun e he => fastMasks7_subset (fastRow6_4_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_5_checked.1, fun e he => fastMasks7_subset (fastRow6_5_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow6_6_checked.1, fun e he => fastMasks7_subset (fastRow6_6_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight

module

public import Erdos1162.FastMaskData

/-!
# Layer 5 certificates of the fast subgroup mask census

The list `fastRows5` contains 31 certified rows for the order-32 subgroups of the degree-eight
binary-tree group. Each row lists its members and its index-two extensions in `fastMasks6`.
`fastRows5_masks` identifies the row masks with `fastMasks5`, and `fastRows5_checks` verifies the
row checks and membership of all extension masks in the full census.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def fastRow5_0 : FastRow := ⟨4003321963775746628980877734491390723, [⟨0⟩, ⟨1⟩, ⟨8⟩, ⟨9⟩, ⟨16⟩, ⟨17⟩, ⟨24⟩, ⟨25⟩, ⟨32⟩, ⟨33⟩, ⟨40⟩, ⟨41⟩, ⟨48⟩, ⟨49⟩, ⟨56⟩, ⟨57⟩, ⟨64⟩, ⟨65⟩, ⟨72⟩, ⟨73⟩, ⟨80⟩, ⟨81⟩, ⟨88⟩, ⟨89⟩, ⟨96⟩, ⟨97⟩, ⟨104⟩, ⟨105⟩, ⟨112⟩, ⟨113⟩, ⟨120⟩, ⟨121⟩], [(⟨6⟩, 260215927645423530883757052741940396995)]⟩

theorem fastRow5_0_checked : fastRow5_0.checked ∧
    ∀ entry ∈ fastRow5_0.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_1 : FastRow := ⟨4050235191345198725203904916502612995, [⟨0⟩, ⟨1⟩, ⟨10⟩, ⟨11⟩, ⟨18⟩, ⟨19⟩, ⟨24⟩, ⟨25⟩, ⟨36⟩, ⟨37⟩, ⟨46⟩, ⟨47⟩, ⟨54⟩, ⟨55⟩, ⟨60⟩, ⟨61⟩, ⟨68⟩, ⟨69⟩, ⟨78⟩, ⟨79⟩, ⟨86⟩, ⟨87⟩, ⟨92⟩, ⟨93⟩, ⟨96⟩, ⟨97⟩, ⟨106⟩, ⟨107⟩, ⟨114⟩, ⟨115⟩, ⟨120⟩, ⟨121⟩], [(⟨6⟩, 259512229402444357352478392854987422915)]⟩

theorem fastRow5_1_checked : fastRow5_1.checked ∧
    ∀ entry ∈ fastRow5_1.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_2 : FastRow := ⟨4237888033856722959720982217782996995, [⟨0⟩, ⟨1⟩, ⟨12⟩, ⟨13⟩, ⟨20⟩, ⟨21⟩, ⟨24⟩, ⟨25⟩, ⟨34⟩, ⟨35⟩, ⟨46⟩, ⟨47⟩, ⟨54⟩, ⟨55⟩, ⟨58⟩, ⟨59⟩, ⟨66⟩, ⟨67⟩, ⟨78⟩, ⟨79⟩, ⟨86⟩, ⟨87⟩, ⟨90⟩, ⟨91⟩, ⟨96⟩, ⟨97⟩, ⟨108⟩, ⟨109⟩, ⟨116⟩, ⟨117⟩, ⟨120⟩, ⟨121⟩], [(⟨6⟩, 259512229402444357352478392854987422915)]⟩

theorem fastRow5_2_checked : fastRow5_2.checked ∧
    ∀ entry ∈ fastRow5_2.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_3 : FastRow := ⟨4988499503946589572771001576225554435, [⟨0⟩, ⟨1⟩, ⟨14⟩, ⟨15⟩, ⟨22⟩, ⟨23⟩, ⟨24⟩, ⟨25⟩, ⟨38⟩, ⟨39⟩, ⟨40⟩, ⟨41⟩, ⟨48⟩, ⟨49⟩, ⟨62⟩, ⟨63⟩, ⟨70⟩, ⟨71⟩, ⟨72⟩, ⟨73⟩, ⟨80⟩, ⟨81⟩, ⟨94⟩, ⟨95⟩, ⟨96⟩, ⟨97⟩, ⟨110⟩, ⟨111⟩, ⟨118⟩, ⟨119⟩, ⟨120⟩, ⟨121⟩], [(⟨6⟩, 260215927645423530883757052741940396995)]⟩

theorem fastRow5_3_checked : fastRow5_3.checked ∧
    ∀ entry ∈ fastRow5_3.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_4 : FastRow := ⟨6672203272959577714968129557485651205, [⟨0⟩, ⟨2⟩, ⟨8⟩, ⟨10⟩, ⟨16⟩, ⟨18⟩, ⟨24⟩, ⟨26⟩, ⟨32⟩, ⟨34⟩, ⟨40⟩, ⟨42⟩, ⟨48⟩, ⟨50⟩, ⟨56⟩, ⟨58⟩, ⟨64⟩, ⟨66⟩, ⟨72⟩, ⟨74⟩, ⟨80⟩, ⟨82⟩, ⟨88⟩, ⟨90⟩, ⟨96⟩, ⟨98⟩, ⟨104⟩, ⟨106⟩, ⟨112⟩, ⟨114⟩, ⟨120⟩, ⟨122⟩], [(⟨4⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_4_checked : fastRow5_4.checked ∧
    ∀ entry ∈ fastRow5_4.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_5 : FastRow := ⟨6672203296261978454457640613147116805, [⟨0⟩, ⟨2⟩, ⟨8⟩, ⟨10⟩, ⟨16⟩, ⟨18⟩, ⟨24⟩, ⟨26⟩, ⟨36⟩, ⟨38⟩, ⟨44⟩, ⟨46⟩, ⟨52⟩, ⟨54⟩, ⟨60⟩, ⟨62⟩, ⟨68⟩, ⟨70⟩, ⟨76⟩, ⟨78⟩, ⟨84⟩, ⟨86⟩, ⟨92⟩, ⟨94⟩, ⟨96⟩, ⟨98⟩, ⟨104⟩, ⟨106⟩, ⟨112⟩, ⟨114⟩, ⟨120⟩, ⟨122⟩], [(⟨4⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_5_checked : fastRow5_5.checked ∧
    ∀ entry ∈ fastRow5_5.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_6 : FastRow := ⟨7063146718160987276368218324147916805, [⟨0⟩, ⟨2⟩, ⟨12⟩, ⟨14⟩, ⟨20⟩, ⟨22⟩, ⟨24⟩, ⟨26⟩, ⟨32⟩, ⟨34⟩, ⟨44⟩, ⟨46⟩, ⟨52⟩, ⟨54⟩, ⟨56⟩, ⟨58⟩, ⟨64⟩, ⟨66⟩, ⟨76⟩, ⟨78⟩, ⟨84⟩, ⟨86⟩, ⟨88⟩, ⟨90⟩, ⟨96⟩, ⟨98⟩, ⟨108⟩, ⟨110⟩, ⟨116⟩, ⟨118⟩, ⟨120⟩, ⟨122⟩], [(⟨4⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_6_checked : fastRow5_6.checked ∧
    ∀ entry ∈ fastRow5_6.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_7 : FastRow := ⟨7063146741281340787900718383570636805, [⟨0⟩, ⟨2⟩, ⟨12⟩, ⟨14⟩, ⟨20⟩, ⟨22⟩, ⟨24⟩, ⟨26⟩, ⟨36⟩, ⟨38⟩, ⟨40⟩, ⟨42⟩, ⟨48⟩, ⟨50⟩, ⟨60⟩, ⟨62⟩, ⟨68⟩, ⟨70⟩, ⟨72⟩, ⟨74⟩, ⟨80⟩, ⟨82⟩, ⟨92⟩, ⟨94⟩, ⟨96⟩, ⟨98⟩, ⟨108⟩, ⟨110⟩, ⟨116⟩, ⟨118⟩, ⟨120⟩, ⟨122⟩], [(⟨4⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_7_checked : fastRow5_7.checked ∧
    ∀ entry ∈ fastRow5_7.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_8 : FastRow := ⟨22685491128062564230891640495451214097, [⟨0⟩, ⟨4⟩, ⟨8⟩, ⟨12⟩, ⟨16⟩, ⟨20⟩, ⟨24⟩, ⟨28⟩, ⟨32⟩, ⟨36⟩, ⟨40⟩, ⟨44⟩, ⟨48⟩, ⟨52⟩, ⟨56⟩, ⟨60⟩, ⟨64⟩, ⟨68⟩, ⟨72⟩, ⟨76⟩, ⟨80⟩, ⟨84⟩, ⟨88⟩, ⟨92⟩, ⟨96⟩, ⟨100⟩, ⟨104⟩, ⟨108⟩, ⟨112⟩, ⟨116⟩, ⟨120⟩, ⟨124⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_8_checked : fastRow5_8.checked ∧
    ∀ entry ∈ fastRow5_8.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_9 : FastRow := ⟨22685491143908196733744508013301010705, [⟨0⟩, ⟨4⟩, ⟨8⟩, ⟨12⟩, ⟨16⟩, ⟨20⟩, ⟨24⟩, ⟨28⟩, ⟨34⟩, ⟨38⟩, ⟨42⟩, ⟨46⟩, ⟨50⟩, ⟨54⟩, ⟨58⟩, ⟨62⟩, ⟨66⟩, ⟨70⟩, ⟨74⟩, ⟨78⟩, ⟨82⟩, ⟨86⟩, ⟨90⟩, ⟨94⟩, ⟨96⟩, ⟨100⟩, ⟨104⟩, ⟨108⟩, ⟨112⟩, ⟨116⟩, ⟨120⟩, ⟨124⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_9_checked : fastRow5_9.checked ∧
    ∀ entry ∈ fastRow5_9.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_10 : FastRow := ⟨22951332670799522732643700856781554705, [⟨0⟩, ⟨4⟩, ⟨10⟩, ⟨14⟩, ⟨18⟩, ⟨22⟩, ⟨24⟩, ⟨28⟩, ⟨32⟩, ⟨36⟩, ⟨42⟩, ⟨46⟩, ⟨50⟩, ⟨54⟩, ⟨56⟩, ⟨60⟩, ⟨64⟩, ⟨68⟩, ⟨74⟩, ⟨78⟩, ⟨82⟩, ⟨86⟩, ⟨88⟩, ⟨92⟩, ⟨96⟩, ⟨100⟩, ⟨106⟩, ⟨110⟩, ⟨114⟩, ⟨118⟩, ⟨120⟩, ⟨124⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_10_checked : fastRow5_10.checked ∧
    ∀ entry ∈ fastRow5_10.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_11 : FastRow := ⟨22951332686521363120485800897189004305, [⟨0⟩, ⟨4⟩, ⟨10⟩, ⟨14⟩, ⟨18⟩, ⟨22⟩, ⟨24⟩, ⟨28⟩, ⟨34⟩, ⟨38⟩, ⟨40⟩, ⟨44⟩, ⟨48⟩, ⟨52⟩, ⟨58⟩, ⟨62⟩, ⟨66⟩, ⟨70⟩, ⟨72⟩, ⟨76⟩, ⟨80⟩, ⟨84⟩, ⟨90⟩, ⟨94⟩, ⟨96⟩, ⟨100⟩, ⟨106⟩, ⟨110⟩, ⟨114⟩, ⟨118⟩, ⟨120⟩, ⟨124⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_11_checked : fastRow5_11.checked ∧
    ∀ entry ∈ fastRow5_11.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_12 : FastRow := ⟨86504076467481452450826130951662474305, [⟨0⟩, ⟨6⟩, ⟨10⟩, ⟨12⟩, ⟨18⟩, ⟨20⟩, ⟨24⟩, ⟨30⟩, ⟨34⟩, ⟨36⟩, ⟨40⟩, ⟨46⟩, ⟨48⟩, ⟨54⟩, ⟨58⟩, ⟨60⟩, ⟨66⟩, ⟨68⟩, ⟨72⟩, ⟨78⟩, ⟨80⟩, ⟨86⟩, ⟨90⟩, ⟨92⟩, ⟨96⟩, ⟨102⟩, ⟨106⟩, ⟨108⟩, ⟨114⟩, ⟨116⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113427455640312821154458202477256070485), (⟨3⟩, 140350834813144189858090274002849666665), (⟨1⟩, 259512229402444357352478392854987422915)]⟩

theorem fastRow5_12_checked : fastRow5_12.checked ∧
    ∀ entry ∈ fastRow5_12.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_13 : FastRow := ⟨86504076481353664557745630987316106305, [⟨0⟩, ⟨6⟩, ⟨10⟩, ⟨12⟩, ⟨18⟩, ⟨20⟩, ⟨24⟩, ⟨30⟩, ⟨32⟩, ⟨38⟩, ⟨42⟩, ⟨44⟩, ⟨50⟩, ⟨52⟩, ⟨56⟩, ⟨62⟩, ⟨64⟩, ⟨70⟩, ⟨74⟩, ⟨76⟩, ⟨82⟩, ⟨84⟩, ⟨88⟩, ⟨94⟩, ⟨96⟩, ⟨102⟩, ⟨106⟩, ⟨108⟩, ⟨114⟩, ⟨116⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_13_checked : fastRow5_13.checked ∧
    ∀ entry ∈ fastRow5_13.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_14 : FastRow := ⟨86608328059033922603608154638618470465, [⟨0⟩, ⟨6⟩, ⟨11⟩, ⟨13⟩, ⟨19⟩, ⟨21⟩, ⟨24⟩, ⟨30⟩, ⟨35⟩, ⟨37⟩, ⟨40⟩, ⟨46⟩, ⟨48⟩, ⟨54⟩, ⟨59⟩, ⟨61⟩, ⟨67⟩, ⟨69⟩, ⟨72⟩, ⟨78⟩, ⟨80⟩, ⟨86⟩, ⟨91⟩, ⟨93⟩, ⟨96⟩, ⟨102⟩, ⟨107⟩, ⟨109⟩, ⟨115⟩, ⟨117⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113870524904410819303781803146819054165), (⟨3⟩, 140116268732151132014330720707198675305), (⟨1⟩, 259512229402444357352478392854987422915)]⟩

theorem fastRow5_14_checked : fastRow5_14.checked ∧
    ∀ entry ∈ fastRow5_14.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_15 : FastRow := ⟨86738642534493069850891977613916586305, [⟨0⟩, ⟨6⟩, ⟨8⟩, ⟨14⟩, ⟨16⟩, ⟨22⟩, ⟨24⟩, ⟨30⟩, ⟨34⟩, ⟨36⟩, ⟨42⟩, ⟨44⟩, ⟨50⟩, ⟨52⟩, ⟨58⟩, ⟨60⟩, ⟨66⟩, ⟨68⟩, ⟨74⟩, ⟨76⟩, ⟨82⟩, ⟨84⟩, ⟨90⟩, ⟨92⟩, ⟨96⟩, ⟨102⟩, ⟨104⟩, ⟨110⟩, ⟨112⟩, ⟨118⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_15_checked : fastRow5_15.checked ∧
    ∀ entry ∈ fastRow5_15.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_16 : FastRow := ⟨86738642548474510294585684247313465665, [⟨0⟩, ⟨6⟩, ⟨8⟩, ⟨14⟩, ⟨16⟩, ⟨22⟩, ⟨24⟩, ⟨30⟩, ⟨32⟩, ⟨38⟩, ⟨40⟩, ⟨46⟩, ⟨48⟩, ⟨54⟩, ⟨56⟩, ⟨62⟩, ⟨64⟩, ⟨70⟩, ⟨72⟩, ⟨78⟩, ⟨80⟩, ⟨86⟩, ⟨88⟩, ⟨94⟩, ⟨96⟩, ⟨102⟩, ⟨104⟩, ⟨110⟩, ⟨112⟩, ⟨118⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113427455640312821154458202477256070485), (⟨3⟩, 140116268732151132014330720707198675305), (⟨1⟩, 260215927645423530883757052741940396995)]⟩

theorem fastRow5_16_checked : fastRow5_16.checked ∧
    ∀ entry ∈ fastRow5_16.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_17 : FastRow := ⟨87077460221020038291127261229920453185, [⟨0⟩, ⟨6⟩, ⟨9⟩, ⟨15⟩, ⟨17⟩, ⟨23⟩, ⟨24⟩, ⟨30⟩, ⟨33⟩, ⟨39⟩, ⟨40⟩, ⟨46⟩, ⟨48⟩, ⟨54⟩, ⟨57⟩, ⟨63⟩, ⟨65⟩, ⟨71⟩, ⟨72⟩, ⟨78⟩, ⟨80⟩, ⟨86⟩, ⟨89⟩, ⟨95⟩, ⟨96⟩, ⟨102⟩, ⟨105⟩, ⟨111⟩, ⟨113⟩, ⟨119⟩, ⟨120⟩, ⟨126⟩], [(⟨2⟩, 113870524904410819303781803146819054165), (⟨3⟩, 140350834813144189858090274002849666665), (⟨1⟩, 260215927645423530883757052741940396995)]⟩

theorem fastRow5_17_checked : fastRow5_17.checked ∧
    ∀ entry ∈ fastRow5_17.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_18 : FastRow := ⟨112984386376214823005134601807693086805, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨40⟩, ⟨42⟩, ⟨44⟩, ⟨46⟩, ⟨48⟩, ⟨50⟩, ⟨52⟩, ⟨54⟩, ⟨72⟩, ⟨74⟩, ⟨76⟩, ⟨78⟩, ⟨80⟩, ⟨82⟩, ⟨84⟩, ⟨86⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨8⟩, 113427455640312821154458202477256070485), (⟨9⟩, 113870524904410819303781803146819054165), (⟨1⟩, 338953159128644469015403805423079260415)]⟩

theorem fastRow5_18_checked : fastRow5_18.checked ∧
    ∀ entry ∈ fastRow5_18.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_19 : FastRow := ⟨112984386376317983100976908038895042645, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨41⟩, ⟨43⟩, ⟨45⟩, ⟨47⟩, ⟨49⟩, ⟨51⟩, ⟨53⟩, ⟨55⟩, ⟨73⟩, ⟨75⟩, ⟨77⟩, ⟨79⟩, ⟨81⟩, ⟨83⟩, ⟨85⟩, ⟨87⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨1⟩, 338953159128644469015403805423079260415)]⟩

theorem fastRow5_19_checked : fastRow5_19.checked ∧
    ∀ entry ∈ fastRow5_19.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_20 : FastRow := ⟨112984386402417890318204768541705502805, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨32⟩, ⟨34⟩, ⟨36⟩, ⟨38⟩, ⟨56⟩, ⟨58⟩, ⟨60⟩, ⟨62⟩, ⟨64⟩, ⟨66⟩, ⟨68⟩, ⟨70⟩, ⟨88⟩, ⟨90⟩, ⟨92⟩, ⟨94⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨8⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_20_checked : fastRow5_20.checked ∧
    ∀ entry ∈ fastRow5_20.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_21 : FastRow := ⟨113427455613903433649703423280839742805, [⟨0⟩, ⟨2⟩, ⟨4⟩, ⟨6⟩, ⟨8⟩, ⟨10⟩, ⟨12⟩, ⟨14⟩, ⟨16⟩, ⟨18⟩, ⟨20⟩, ⟨22⟩, ⟨24⟩, ⟨26⟩, ⟨28⟩, ⟨30⟩, ⟨96⟩, ⟨98⟩, ⟨100⟩, ⟨102⟩, ⟨104⟩, ⟨106⟩, ⟨108⟩, ⟨110⟩, ⟨112⟩, ⟨114⟩, ⟨116⟩, ⟨118⟩, ⟨120⟩, ⟨122⟩, ⟨124⟩, ⟨126⟩], [(⟨32⟩, 113427455640312821154458202477256070485)]⟩

theorem fastRow5_21_checked : fastRow5_21.checked ∧
    ∀ entry ∈ fastRow5_21.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_22 : FastRow := ⟨139568947876500663712225096350679695465, [⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨24⟩, ⟨27⟩, ⟨29⟩, ⟨30⟩, ⟨40⟩, ⟨43⟩, ⟨45⟩, ⟨46⟩, ⟨48⟩, ⟨51⟩, ⟨53⟩, ⟨54⟩, ⟨72⟩, ⟨75⟩, ⟨77⟩, ⟨78⟩, ⟨80⟩, ⟨83⟩, ⟨85⟩, ⟨86⟩, ⟨96⟩, ⟨99⟩, ⟨101⟩, ⟨102⟩, ⟨120⟩, ⟨123⟩, ⟨125⟩, ⟨126⟩], [(⟨8⟩, 140116268732151132014330720707198675305), (⟨9⟩, 140350834813144189858090274002849666665), (⟨1⟩, 338953159128644469015403805423079260415)]⟩

theorem fastRow5_22_checked : fastRow5_22.checked ∧
    ∀ entry ∈ fastRow5_22.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_23 : FastRow := ⟨139568947876555277880612199649551319145, [⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨6⟩, ⟨24⟩, ⟨27⟩, ⟨29⟩, ⟨30⟩, ⟨41⟩, ⟨42⟩, ⟨44⟩, ⟨47⟩, ⟨49⟩, ⟨50⟩, ⟨52⟩, ⟨55⟩, ⟨73⟩, ⟨74⟩, ⟨76⟩, ⟨79⟩, ⟨81⟩, ⟨82⟩, ⟨84⟩, ⟨87⟩, ⟨96⟩, ⟨99⟩, ⟨101⟩, ⟨102⟩, ⟨120⟩, ⟨123⟩, ⟨125⟩, ⟨126⟩], [(⟨1⟩, 338953159128644469015403805423079260415)]⟩

theorem fastRow5_23_checked : fastRow5_23.checked ∧
    ∀ entry ∈ fastRow5_23.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_24 : FastRow := ⟨171595523590343997248411934497397282945, [⟨0⟩, ⟨7⟩, ⟨11⟩, ⟨12⟩, ⟨19⟩, ⟨20⟩, ⟨24⟩, ⟨31⟩, ⟨34⟩, ⟨37⟩, ⟨41⟩, ⟨46⟩, ⟨49⟩, ⟨54⟩, ⟨58⟩, ⟨61⟩, ⟨66⟩, ⟨69⟩, ⟨73⟩, ⟨78⟩, ⟨81⟩, ⟨86⟩, ⟨90⟩, ⟨93⟩, ⟨96⟩, ⟨103⟩, ⟨107⟩, ⟨108⟩, ⟨115⟩, ⟨116⟩, ⟨120⟩, ⟨127⟩], [(⟨1⟩, 259512229402444357352478392854987422915)]⟩

theorem fastRow5_24_checked : fastRow5_24.checked ∧
    ∀ entry ∈ fastRow5_24.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_25 : FastRow := ⟨171658074537847838659917626931157410945, [⟨0⟩, ⟨7⟩, ⟨10⟩, ⟨13⟩, ⟨18⟩, ⟨21⟩, ⟨24⟩, ⟨31⟩, ⟨35⟩, ⟨36⟩, ⟨41⟩, ⟨46⟩, ⟨49⟩, ⟨54⟩, ⟨59⟩, ⟨60⟩, ⟨67⟩, ⟨68⟩, ⟨73⟩, ⟨78⟩, ⟨81⟩, ⟨86⟩, ⟨91⟩, ⟨92⟩, ⟨96⟩, ⟨103⟩, ⟨106⟩, ⟨109⟩, ⟨114⟩, ⟨117⟩, ⟨120⟩, ⟨127⟩], [(⟨1⟩, 259512229402444357352478392854987422915)]⟩

theorem fastRow5_25_checked : fastRow5_25.checked ∧
    ∀ entry ∈ fastRow5_25.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_26 : FastRow := ⟨171814451928966824064914367969218413185, [⟨0⟩, ⟨7⟩, ⟨9⟩, ⟨14⟩, ⟨17⟩, ⟨22⟩, ⟨24⟩, ⟨31⟩, ⟨33⟩, ⟨38⟩, ⟨40⟩, ⟨47⟩, ⟨48⟩, ⟨55⟩, ⟨57⟩, ⟨62⟩, ⟨65⟩, ⟨70⟩, ⟨72⟩, ⟨79⟩, ⟨80⟩, ⟨87⟩, ⟨89⟩, ⟨94⟩, ⟨96⟩, ⟨103⟩, ⟨105⟩, ⟨110⟩, ⟨113⟩, ⟨118⟩, ⟨120⟩, ⟨127⟩], [(⟨1⟩, 260215927645423530883757052741940396995)]⟩

theorem fastRow5_26_checked : fastRow5_26.checked ∧
    ∀ entry ∈ fastRow5_26.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_27 : FastRow := ⟨172142844442357105046177742583129801089, [⟨0⟩, ⟨7⟩, ⟨8⟩, ⟨15⟩, ⟨16⟩, ⟨23⟩, ⟨24⟩, ⟨31⟩, ⟨32⟩, ⟨39⟩, ⟨40⟩, ⟨47⟩, ⟨48⟩, ⟨55⟩, ⟨56⟩, ⟨63⟩, ⟨64⟩, ⟨71⟩, ⟨72⟩, ⟨79⟩, ⟨80⟩, ⟨87⟩, ⟨88⟩, ⟨95⟩, ⟨96⟩, ⟨103⟩, ⟨104⟩, ⟨111⟩, ⟨112⟩, ⟨119⟩, ⟨120⟩, ⟨127⟩], [(⟨1⟩, 260215927645423530883757052741940396995)]⟩

theorem fastRow5_27_checked : fastRow5_27.checked ∧
    ∀ entry ∈ fastRow5_27.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_28 : FastRow := ⟨259199474627623104388971011897504563395, [⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩, ⟨24⟩, ⟨25⟩, ⟨30⟩, ⟨31⟩, ⟨42⟩, ⟨43⟩, ⟨44⟩, ⟨45⟩, ⟨50⟩, ⟨51⟩, ⟨52⟩, ⟨53⟩, ⟨74⟩, ⟨75⟩, ⟨76⟩, ⟨77⟩, ⟨82⟩, ⟨83⟩, ⟨84⟩, ⟨85⟩, ⟨96⟩, ⟨97⟩, ⟨102⟩, ⟨103⟩, ⟨120⟩, ⟨121⟩, ⟨126⟩, ⟨127⟩], [(⟨2⟩, 338953159128644469015403805423079260415)]⟩

theorem fastRow5_28_checked : fastRow5_28.checked ∧
    ∀ entry ∈ fastRow5_28.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_29 : FastRow := ⟨259199474627786946894132321794119434435, [⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩, ⟨24⟩, ⟨25⟩, ⟨30⟩, ⟨31⟩, ⟨40⟩, ⟨41⟩, ⟨46⟩, ⟨47⟩, ⟨48⟩, ⟨49⟩, ⟨54⟩, ⟨55⟩, ⟨72⟩, ⟨73⟩, ⟨78⟩, ⟨79⟩, ⟨80⟩, ⟨81⟩, ⟨86⟩, ⟨87⟩, ⟨96⟩, ⟨97⟩, ⟨102⟩, ⟨103⟩, ⟨120⟩, ⟨121⟩, ⟨126⟩, ⟨127⟩], [(⟨10⟩, 259512229402444357352478392854987422915), (⟨8⟩, 260215927645423530883757052741940396995), (⟨2⟩, 338953159128644469015403805423079260415)]⟩

theorem fastRow5_29_checked : fastRow5_29.checked ∧
    ∀ entry ∈ fastRow5_29.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRow5_30 : FastRow := ⟨338953159128334988727876886729473392895, [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ⟨7⟩, ⟨24⟩, ⟨25⟩, ⟨26⟩, ⟨27⟩, ⟨28⟩, ⟨29⟩, ⟨30⟩, ⟨31⟩, ⟨96⟩, ⟨97⟩, ⟨98⟩, ⟨99⟩, ⟨100⟩, ⟨101⟩, ⟨102⟩, ⟨103⟩, ⟨120⟩, ⟨121⟩, ⟨122⟩, ⟨123⟩, ⟨124⟩, ⟨125⟩, ⟨126⟩, ⟨127⟩], [(⟨40⟩, 338953159128644469015403805423079260415)]⟩

theorem fastRow5_30_checked : fastRow5_30.checked ∧
    ∀ entry ∈ fastRow5_30.extensions, entry.2 ∈ fastMasks6 := by
  decide +kernel

def fastRows5 : List FastRow := [
  fastRow5_0,
  fastRow5_1,
  fastRow5_2,
  fastRow5_3,
  fastRow5_4,
  fastRow5_5,
  fastRow5_6,
  fastRow5_7,
  fastRow5_8,
  fastRow5_9,
  fastRow5_10,
  fastRow5_11,
  fastRow5_12,
  fastRow5_13,
  fastRow5_14,
  fastRow5_15,
  fastRow5_16,
  fastRow5_17,
  fastRow5_18,
  fastRow5_19,
  fastRow5_20,
  fastRow5_21,
  fastRow5_22,
  fastRow5_23,
  fastRow5_24,
  fastRow5_25,
  fastRow5_26,
  fastRow5_27,
  fastRow5_28,
  fastRow5_29,
  fastRow5_30]

theorem fastRows5_masks : fastRows5.map FastRow.mask = fastMasks5 := rfl

theorem fastRows5_checks : List.Forall (fun r => r.checked ∧
    ∀ entry ∈ r.extensions, entry.2 ∈ fastMasks) fastRows5 := by
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_0_checked.1, fun e he => fastMasks6_subset (fastRow5_0_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_1_checked.1, fun e he => fastMasks6_subset (fastRow5_1_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_2_checked.1, fun e he => fastMasks6_subset (fastRow5_2_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_3_checked.1, fun e he => fastMasks6_subset (fastRow5_3_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_4_checked.1, fun e he => fastMasks6_subset (fastRow5_4_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_5_checked.1, fun e he => fastMasks6_subset (fastRow5_5_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_6_checked.1, fun e he => fastMasks6_subset (fastRow5_6_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_7_checked.1, fun e he => fastMasks6_subset (fastRow5_7_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_8_checked.1, fun e he => fastMasks6_subset (fastRow5_8_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_9_checked.1, fun e he => fastMasks6_subset (fastRow5_9_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_10_checked.1, fun e he => fastMasks6_subset (fastRow5_10_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_11_checked.1, fun e he => fastMasks6_subset (fastRow5_11_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_12_checked.1, fun e he => fastMasks6_subset (fastRow5_12_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_13_checked.1, fun e he => fastMasks6_subset (fastRow5_13_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_14_checked.1, fun e he => fastMasks6_subset (fastRow5_14_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_15_checked.1, fun e he => fastMasks6_subset (fastRow5_15_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_16_checked.1, fun e he => fastMasks6_subset (fastRow5_16_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_17_checked.1, fun e he => fastMasks6_subset (fastRow5_17_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_18_checked.1, fun e he => fastMasks6_subset (fastRow5_18_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_19_checked.1, fun e he => fastMasks6_subset (fastRow5_19_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_20_checked.1, fun e he => fastMasks6_subset (fastRow5_20_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_21_checked.1, fun e he => fastMasks6_subset (fastRow5_21_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_22_checked.1, fun e he => fastMasks6_subset (fastRow5_22_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_23_checked.1, fun e he => fastMasks6_subset (fastRow5_23_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_24_checked.1, fun e he => fastMasks6_subset (fastRow5_24_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_25_checked.1, fun e he => fastMasks6_subset (fastRow5_25_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_26_checked.1, fun e he => fastMasks6_subset (fastRow5_26_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_27_checked.1, fun e he => fastMasks6_subset (fastRow5_27_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_28_checked.1, fun e he => fastMasks6_subset (fastRow5_28_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_29_checked.1, fun e he => fastMasks6_subset (fastRow5_29_checked.2 e he)⟩, ?_⟩
  apply (List.forall_cons _ _ _).mpr
  refine ⟨⟨fastRow5_30_checked.1, fun e he => fastMasks6_subset (fastRow5_30_checked.2 e he)⟩, ?_⟩
  trivial

end Erdos1162.TreeSylowEight

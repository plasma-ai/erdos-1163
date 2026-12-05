module

public import Erdos1162.ElementaryEightMoveData0
public import Erdos1162.ElementaryEightMoveData1
public import Erdos1162.ElementaryEightMoveData2
public import Erdos1162.ElementaryEightMoveData3
public import Erdos1162.ElementaryEightMoveData4
public import Erdos1162.ElementaryEightMoveData5
public import Erdos1162.ElementaryEightMoveData6
public import Erdos1162.ElementaryEightMoveData7
import Mathlib.Tactic.FinCases

/-!
# Move table for the regular eight-label menu

Collects the move lists `regularMoves0` to `regularMoves46` into `regularMoves`, checks that row 0
of `regularRows` is the zero submodule with zero seeds (`regularZeroMask`, `regularZeroSeeds`), and
verifies that the moves of every row pass `checkMoves` (`regularMoves_checked`). These are the
closure hypotheses under which the 47-row menu covers every stable submodule.
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def regularMoves : Fin 47 → List (Move 47) := ![
  regularMoves0,
  regularMoves1,
  regularMoves2,
  regularMoves3,
  regularMoves4,
  regularMoves5,
  regularMoves6,
  regularMoves7,
  regularMoves8,
  regularMoves9,
  regularMoves10,
  regularMoves11,
  regularMoves12,
  regularMoves13,
  regularMoves14,
  regularMoves15,
  regularMoves16,
  regularMoves17,
  regularMoves18,
  regularMoves19,
  regularMoves20,
  regularMoves21,
  regularMoves22,
  regularMoves23,
  regularMoves24,
  regularMoves25,
  regularMoves26,
  regularMoves27,
  regularMoves28,
  regularMoves29,
  regularMoves30,
  regularMoves31,
  regularMoves32,
  regularMoves33,
  regularMoves34,
  regularMoves35,
  regularMoves36,
  regularMoves37,
  regularMoves38,
  regularMoves39,
  regularMoves40,
  regularMoves41,
  regularMoves42,
  regularMoves43,
  regularMoves44,
  regularMoves45,
  regularMoves46]

theorem regularZeroMask : (regularRows 0).mask = singletonMask 0 := by decide +kernel

theorem regularZeroSeeds : ∀ i, (regularRows 0).seeds i = 0 := by decide +kernel

theorem regularMoves_checked : ∀ i, checkMoves regularRows i (regularMoves i) = true := by
  intro i
  fin_cases i
  · exact regularMoves0_checked
  · exact regularMoves1_checked
  · exact regularMoves2_checked
  · exact regularMoves3_checked
  · exact regularMoves4_checked
  · exact regularMoves5_checked
  · exact regularMoves6_checked
  · exact regularMoves7_checked
  · exact regularMoves8_checked
  · exact regularMoves9_checked
  · exact regularMoves10_checked
  · exact regularMoves11_checked
  · exact regularMoves12_checked
  · exact regularMoves13_checked
  · exact regularMoves14_checked
  · exact regularMoves15_checked
  · exact regularMoves16_checked
  · exact regularMoves17_checked
  · exact regularMoves18_checked
  · exact regularMoves19_checked
  · exact regularMoves20_checked
  · exact regularMoves21_checked
  · exact regularMoves22_checked
  · exact regularMoves23_checked
  · exact regularMoves24_checked
  · exact regularMoves25_checked
  · exact regularMoves26_checked
  · exact regularMoves27_checked
  · exact regularMoves28_checked
  · exact regularMoves29_checked
  · exact regularMoves30_checked
  · exact regularMoves31_checked
  · exact regularMoves32_checked
  · exact regularMoves33_checked
  · exact regularMoves34_checked
  · exact regularMoves35_checked
  · exact regularMoves36_checked
  · exact regularMoves37_checked
  · exact regularMoves38_checked
  · exact regularMoves39_checked
  · exact regularMoves40_checked
  · exact regularMoves41_checked
  · exact regularMoves42_checked
  · exact regularMoves43_checked
  · exact regularMoves44_checked
  · exact regularMoves45_checked
  · exact regularMoves46_checked

end Erdos1162.ElementaryEightModule

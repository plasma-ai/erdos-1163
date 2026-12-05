module

public import Erdos1162.ElementaryEightSeedRows
import Mathlib.Tactic.FinCases

/-!
# Regular eight-label moves for rows 42 to 46

Data for the regular eight-label menu: the move lists `regularMoves42` to `regularMoves46` (the last
one empty), each with a kernel check that it passes `checkMoves regularRows` for its row
(`regularMoves42_checked` to `regularMoves46_checked`). `ElementaryEightMoveData` collects them.
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def regularMoves42 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨4, 46, ![(0, 4), (0, 0), (0, 0)]⟩,
    ⟨5, 45, ![(3, 0), (0, 1), (20, 1)]⟩]

theorem regularMoves42_checked : checkMoves regularRows 42 regularMoves42 = true := by
  decide +kernel

def regularMoves43 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨4, 46, ![(0, 4), (0, 0), (0, 0)]⟩,
    ⟨5, 45, ![(3, 0), (0, 1), (17, 0)]⟩]

theorem regularMoves43_checked : checkMoves regularRows 43 regularMoves43 = true := by
  decide +kernel

def regularMoves44 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨16, 46, ![(0, 16), (0, 0), (0, 0)]⟩,
    ⟨17, 45, ![(3, 0), (5, 0), (0, 1)]⟩]

theorem regularMoves44_checked : checkMoves regularRows 44 regularMoves44 = true := by
  decide +kernel

def regularMoves45 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩]

theorem regularMoves45_checked : checkMoves regularRows 45 regularMoves45 = true := by
  decide +kernel

def regularMoves46 : List (Move 47) := []

theorem regularMoves46_checked : checkMoves regularRows 46 regularMoves46 = true := by
  decide +kernel

end Erdos1162.ElementaryEightModule

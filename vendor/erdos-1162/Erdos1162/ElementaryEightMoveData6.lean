module

public import Erdos1162.ElementaryEightSeedRows
import Mathlib.Tactic.FinCases

/-!
# Regular eight-label moves for rows 36 to 41

Data for the regular eight-label menu: the move lists `regularMoves36` to `regularMoves41`, each
with a kernel check that it passes `checkMoves regularRows` for its row (`regularMoves36_checked` to
`regularMoves41_checked`). `ElementaryEightMoveData` collects them.
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def regularMoves36 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 44, ![(0, 1), (5, 0), (0, 0)]⟩,
    ⟨16, 46, ![(0, 16), (0, 0), (0, 0)]⟩,
    ⟨17, 41, ![(5, 0), (0, 1), (0, 0)]⟩,
    ⟨18, 40, ![(5, 0), (0, 1), (0, 0)]⟩,
    ⟨19, 46, ![(0, 19), (0, 0), (0, 0)]⟩]

theorem regularMoves36_checked : checkMoves regularRows 36 regularMoves36 = true := by
  decide +kernel

def regularMoves37 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨4, 46, ![(0, 4), (0, 0), (0, 0)]⟩,
    ⟨5, 44, ![(3, 0), (0, 1), (0, 0)]⟩,
    ⟨16, 46, ![(0, 16), (0, 0), (0, 0)]⟩,
    ⟨17, 43, ![(3, 0), (0, 1), (0, 0)]⟩,
    ⟨20, 42, ![(3, 0), (0, 1), (0, 0)]⟩,
    ⟨21, 46, ![(0, 21), (0, 0), (0, 0)]⟩]

theorem regularMoves37_checked : checkMoves regularRows 37 regularMoves37 = true := by
  decide +kernel

def regularMoves38 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 45, ![(0, 1), (6, 1), (18, 1)]⟩]

theorem regularMoves38_checked : checkMoves regularRows 38 regularMoves38 = true := by
  decide +kernel

def regularMoves39 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 45, ![(0, 1), (6, 1), (17, 0)]⟩]

theorem regularMoves39_checked : checkMoves regularRows 39 regularMoves39 = true := by
  decide +kernel

def regularMoves40 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 45, ![(0, 1), (5, 0), (18, 1)]⟩]

theorem regularMoves40_checked : checkMoves regularRows 40 regularMoves40 = true := by
  decide +kernel

def regularMoves41 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 45, ![(0, 1), (5, 0), (17, 0)]⟩]

theorem regularMoves41_checked : checkMoves regularRows 41 regularMoves41 = true := by
  decide +kernel

end Erdos1162.ElementaryEightModule

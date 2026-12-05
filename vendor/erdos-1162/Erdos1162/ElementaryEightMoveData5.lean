module

public import Erdos1162.ElementaryEightSeedRows
import Mathlib.Tactic.FinCases

/-!
# Regular eight-label moves for rows 30 to 35

Data for the regular eight-label menu: the move lists `regularMoves30` to `regularMoves35`, each
with a kernel check that it passes `checkMoves regularRows` for its row (`regularMoves30_checked` to
`regularMoves35_checked`). `ElementaryEightMoveData` collects them.
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def regularMoves30 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨4, 46, ![(0, 4), (0, 0), (0, 0)]⟩,
    ⟨5, 44, ![(3, 0), (0, 1), (0, 0)]⟩,
    ⟨16, 46, ![(0, 16), (0, 0), (0, 0)]⟩,
    ⟨17, 43, ![(3, 0), (0, 1), (0, 0)]⟩,
    ⟨20, 42, ![(3, 0), (0, 1), (0, 0)]⟩,
    ⟨21, 46, ![(0, 21), (0, 0), (0, 0)]⟩,
    ⟨64, 46, ![(0, 64), (0, 0), (0, 0)]⟩,
    ⟨65, 42, ![(3, 0), (0, 4), (0, 0)]⟩,
    ⟨68, 43, ![(3, 0), (0, 4), (0, 0)]⟩,
    ⟨69, 46, ![(0, 69), (0, 0), (0, 0)]⟩,
    ⟨80, 44, ![(3, 0), (0, 16), (0, 0)]⟩,
    ⟨81, 46, ![(0, 81), (0, 0), (0, 0)]⟩,
    ⟨84, 46, ![(0, 84), (0, 0), (0, 0)]⟩,
    ⟨85, 37, ![(3, 0), (0, 1), (0, 0)]⟩]

theorem regularMoves30_checked : checkMoves regularRows 30 regularMoves30 = true := by
  decide +kernel

def regularMoves31 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 42, ![(0, 1), (23, 1), (0, 0)]⟩,
    ⟨4, 46, ![(0, 4), (0, 0), (0, 0)]⟩,
    ⟨5, 40, ![(0, 1), (23, 1), (0, 0)]⟩,
    ⟨6, 39, ![(0, 1), (23, 1), (0, 0)]⟩,
    ⟨7, 46, ![(0, 7), (0, 0), (0, 0)]⟩]

theorem regularMoves31_checked : checkMoves regularRows 31 regularMoves31 = true := by
  decide +kernel

def regularMoves32 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 42, ![(0, 1), (20, 0), (0, 0)]⟩,
    ⟨4, 46, ![(0, 4), (0, 0), (0, 0)]⟩,
    ⟨5, 41, ![(0, 1), (20, 1), (0, 0)]⟩,
    ⟨6, 38, ![(0, 1), (20, 1), (0, 0)]⟩,
    ⟨7, 46, ![(0, 7), (0, 0), (0, 0)]⟩]

theorem regularMoves32_checked : checkMoves regularRows 32 regularMoves32 = true := by
  decide +kernel

def regularMoves33 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 43, ![(0, 1), (18, 1), (0, 0)]⟩,
    ⟨4, 46, ![(0, 4), (0, 0), (0, 0)]⟩,
    ⟨5, 40, ![(0, 1), (18, 0), (0, 0)]⟩,
    ⟨6, 38, ![(0, 1), (18, 0), (0, 0)]⟩,
    ⟨7, 46, ![(0, 7), (0, 0), (0, 0)]⟩]

theorem regularMoves33_checked : checkMoves regularRows 33 regularMoves33 = true := by
  decide +kernel

def regularMoves34 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 43, ![(0, 1), (17, 0), (0, 0)]⟩,
    ⟨4, 46, ![(0, 4), (0, 0), (0, 0)]⟩,
    ⟨5, 41, ![(0, 1), (17, 0), (0, 0)]⟩,
    ⟨6, 39, ![(0, 1), (17, 0), (0, 0)]⟩,
    ⟨7, 46, ![(0, 7), (0, 0), (0, 0)]⟩]

theorem regularMoves34_checked : checkMoves regularRows 34 regularMoves34 = true := by
  decide +kernel

def regularMoves35 : List (Move 47) := [
    ⟨1, 46, ![(0, 1), (0, 0), (0, 0)]⟩,
    ⟨2, 46, ![(0, 2), (0, 0), (0, 0)]⟩,
    ⟨3, 44, ![(0, 1), (6, 1), (0, 0)]⟩,
    ⟨16, 46, ![(0, 16), (0, 0), (0, 0)]⟩,
    ⟨17, 39, ![(6, 0), (0, 1), (0, 0)]⟩,
    ⟨18, 38, ![(6, 0), (0, 1), (0, 0)]⟩,
    ⟨19, 46, ![(0, 19), (0, 0), (0, 0)]⟩]

theorem regularMoves35_checked : checkMoves regularRows 35 regularMoves35 = true := by
  decide +kernel

end Erdos1162.ElementaryEightModule

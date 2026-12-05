module

public import Erdos1162.ElementaryEightSeedCoverage
public import Erdos1162.ElementaryEightMoveData

/-!
# Three seeds for stable submodules on eight labels

Every XOR-stable submodule of `BitVec 3 → ℤ/2` coincides with one of the 47 checked rows
`regularRows` (`regular_submodule_row`), and is therefore spanned by the XOR translates of three of
its vectors (`regular_three_seeds`). This is the seed bound stated as `RegularEightSeedBound`.
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

/-- Every stable submodule of the regular binary eight-point module is represented
in the checked mask menu. -/
theorem regular_submodule_row (M : Submodule (ZMod 2) (BitVec 3 → ZMod 2))
    (hM : Stable M) : ∃ i : Fin 47, ∀ v, maskHas (regularRows i).mask v ↔ decode v ∈ M := by
  obtain ⟨i,_,hi⟩ := row_of_closed_menu regularCertifiedRows 0 regularZeroSeeds
    regularMoves regularMoves_checked M hM
  exact ⟨i,hi⟩

/-- Every stable submodule of the regular binary eight-point module is generated
by translates of at most three seeds. -/
theorem regular_three_seeds (M : Submodule (ZMod 2) (BitVec 3 → ZMod 2))
    (hM : ∀ (g : BitVec 3) (v : BitVec 3 → ZMod 2), v ∈ M → (fun i => v (g ^^^ i)) ∈ M) :
    ∃ a : Fin 3 → M, Submodule.span (ZMod 2)
      (Set.range fun gi : BitVec 3 × Fin 3 => fun i => (a gi.2).val (gi.1 ^^^ i)) = M :=
  seed_bound_of_closed_menu regularCertifiedRows 0 regularZeroSeeds regularMoves regularMoves_checked M hM

/-- info: 'Erdos1162.ElementaryEightModule.regular_three_seeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_three_seeds

end Erdos1162.ElementaryEightModule

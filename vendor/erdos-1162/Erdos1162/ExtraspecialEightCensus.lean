module

public import Erdos1162.ExtraspecialBlock
public import Erdos1162.TreeSylowEight

/-!
# Tree words of the degree-eight extraspecial block

The bit mask `blockWordMask` marks the thirty-two words of the binary-tree group of degree eight
whose action lies in `finBlock`. Translating between shear parameters and tree words,
`mem_finBlock_iff_exists_masked_word` shows that `finBlock` consists exactly of the actions of the
masked tree words.
-/

public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBlock

/-- Bit `w` of this number is set exactly for the thirty-two tree words `w` whose action is an
element of `finBlock`. -/
@[expose] def blockWordMask : ℕ := 0xC30000C300C3C30000C3C300C30000C3

/-- The tree word of a shear, read from its action on the eight labels. -/
private def shearWord (q : Q) (c : Bit) : Fin 128 :=
  TreeSylowEight.decode (label.permCongrHom (perm q c))

/-- Shear parameters of a tree word, read from where it sends three of the points. -/
private def wordShear (w : Fin 128) : Q × Bit :=
  let image := fun p : Point => label.symm (TreeSylowEight.bitAction w (label p))
  let base := image 0
  ((base.1, ((image ((1, 0), 0)).2 - base.2, (image ((0, 1), 0)).2 - base.2)), base.2)

private theorem shearWord_spec : ∀ (q : Q) (c : Bit),
    blockWordMask.testBit (shearWord q c).val = true ∧
      ∀ i : Fin 8, label.permCongrHom (perm q c) i =
        TreeSylowEight.bitAction (shearWord q c) i := by
  decide +kernel

private theorem wordShear_spec : ∀ w : Fin 128, blockWordMask.testBit w.val = true →
    ∀ i : Fin 8, label.permCongrHom (perm (wordShear w).1 (wordShear w).2) i =
      TreeSylowEight.bitAction w i := by
  decide +kernel

/-- The relabelled extraspecial group consists of exactly the tree words marked by
`blockWordMask`. -/
theorem mem_finBlock_iff_exists_masked_word {g : Equiv.Perm (Fin 8)} :
    g ∈ finBlock ↔ ∃ w : Fin 128, blockWordMask.testBit w.val = true ∧
      g = TreeSylowEight.action (TreeSylowEight.word w) := by
  constructor
  · rintro ⟨s, ⟨q, c, rfl⟩, rfl⟩
    refine ⟨shearWord q c, (shearWord_spec q c).1, Equiv.ext fun i => ?_⟩
    rw [TreeSylowEight.action_word_eq_bitAction]
    exact (shearWord_spec q c).2 i
  · rintro ⟨w, hw, rfl⟩
    refine ⟨perm (wordShear w).1 (wordShear w).2, ⟨_, _, rfl⟩, Equiv.ext fun i => ?_⟩
    rw [TreeSylowEight.action_word_eq_bitAction]
    exact wordShear_spec w hw i

end Erdos1162.ExtraspecialBlock

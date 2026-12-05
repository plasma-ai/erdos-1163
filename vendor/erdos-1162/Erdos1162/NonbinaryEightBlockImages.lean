module

public import Erdos1162.NonbinaryEightAxes
public import Erdos1162.SmallPacketOrbitCoverage

/-!
# Four-label block images of nonbinary eight-point actions

`nonbinary_eight_imprimitive_block_images` shows that an imprimitive transitive subgroup of `S₈`
that is not a 2-group has a minimal block whose four-label factor (the block top for four pairs, or
the primitive local component for two quartets) is `A₄` or `S₄` after numbering.
-/

public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

private theorem four_label_image_cases {X : Type} [Finite X] (G : Subgroup (Perm X))
    [IsPretransitive G X] (hn : ¬ IsPGroup 2 G) (e : X ≃ Fin 4) :
    numberedGroup G e = alternatingGroup (Fin 4) ∨ numberedGroup G e = ⊤ := by
  apply eq_alternatingGroup_or_top_of_not_isPGroup_two (numberedGroup G e)
  exact fun h => hn (h.of_equiv (numberedGroupEquiv G e).symm)

/-- The actual four-label factor is alternating or symmetric. It is the block
top for four pairs and the primitive local component for two quartets. -/
theorem nonbinary_eight_imprimitive_block_images (U : Subgroup (Perm (Fin 8)))
    [IsPretransitive U (Fin 8)] (hn : ¬ IsPGroup 2 U) (hp : ¬ IsPreprimitive U (Fin 8)) :
    ∃ B : Set (Fin 8), IsMinimalBlock U (0 : Fin 8) B ∧
      ((Nat.card B = 2 ∧ ∃ e : blockSystem U B ≃ Fin 4,
        numberedGroup (inducedGroup U (blockSystem U B)) e = alternatingGroup (Fin 4) ∨
        numberedGroup (inducedGroup U (blockSystem U B)) e = ⊤) ∨
      (Nat.card (blockSystem U B) = 2 ∧ ∃ e : B ≃ Fin 4,
        numberedGroup (inducedGroup (stabilizer U B) B) e = alternatingGroup (Fin 4) ∨
        numberedGroup (inducedGroup (stabilizer U B) B) e = ⊤)) := by
  obtain ⟨B,hB,h | h⟩ := nonbinary_eight_imprimitive_axes U hn hp
  · obtain ⟨hf,hs,hn⟩ := h
    let e := Finite.equivFinOfCardEq hs
    exact ⟨B,hB,Or.inl ⟨hf,e,four_label_image_cases (inducedGroup U (blockSystem U B)) hn e⟩⟩
  · obtain ⟨hf,hs,hn⟩ := h
    let := hB.isPreprimitive_inducedGroup
    let e := Finite.equivFinOfCardEq hf
    exact ⟨B,hB,Or.inr ⟨hs,e,four_label_image_cases (inducedGroup (stabilizer U B) B) hn e⟩⟩

end Erdos1162

/-- info: 'Erdos1162.nonbinary_eight_imprimitive_block_images' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonbinary_eight_imprimitive_block_images

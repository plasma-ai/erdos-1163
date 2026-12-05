module

public import Erdos1162.BinaryHeadFourChainCertificate

/-! The existing three-shear words use the same generic leading operations. -/

set_option autoImplicit false

public section

namespace Erdos1162.BinaryHeadFourChainCertificate


@[expose] def translateOp : BinaryHeadThreeTopPaths.HeadMove → Op 3
  | .deletion i => .derivative i
  | .target => .extra
  | .shear k => .shear k

/-- Translating the operation names preserves the exact two-layer step. -/
theorem shearLabelStep_translateOp (c : Fin 36) (op : BinaryHeadThreeTopPaths.HeadMove)
    (a : AlgebraicNormalForm.TwoLayerMonomial) :
    shearLabelStep (AlgebraicNormalForm.unrelatedTriple c) (translateOp op) a =
      AlgebraicNormalForm.labelStep (AlgebraicNormalForm.unrelatedTriple c) op a := by
  obtain ⟨ℓ,a⟩ := a
  cases op with
  | deletion i =>
    rw [translateOp,shearLabelStep_derivative,AlgebraicNormalForm.labelStep_deletion]
  | target =>
    rw [translateOp,shearLabelStep_extra,AlgebraicNormalForm.labelStep_target]
  | shear k =>
    rw [translateOp,shearLabelStep_shear,AlgebraicNormalForm.labelStep_shear,
      AlgebraicNormalForm.digitUnion_comm]

private theorem step_translateOp (c : Fin 36) (op : BinaryHeadThreeTopPaths.HeadMove) (a : Fin 32) :
    step (AlgebraicNormalForm.unrelatedTriple c) (translateOp op) a =
      AlgebraicNormalForm.labelPositionStep (AlgebraicNormalForm.unrelatedTriple c) op a := by
  rw [step,AlgebraicNormalForm.labelPositionStep,shearLabelStep_translateOp,
    AlgebraicNormalForm.TwoLayerMonomial.coe_positionEquiv]

/-- Each already verified indexed three-shear word replays with generic operations. -/
theorem runSteps_translateOp (c : Fin 36) (ops : List BinaryHeadThreeTopPaths.HeadMove) (a : Fin 32) :
    runSteps (step (AlgebraicNormalForm.unrelatedTriple c)) (ops.map translateOp) a =
      BinaryHeadThreeTopPaths.runMoves
        (AlgebraicNormalForm.labelPositionStep (AlgebraicNormalForm.unrelatedTriple c)) ops a := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons,runSteps,BinaryHeadThreeTopPaths.runMoves,step_translateOp]
    cases h : AlgebraicNormalForm.labelPositionStep (AlgebraicNormalForm.unrelatedTriple c) op a with
    | none => rfl
    | some b => exact ih b

/-- The three-shear chain certificate with the same operator type as the
four-shear certificate. -/
theorem exists_generic_pair_path_of_same_colour_rank_le (c : Fin 36) (a b : Fin 32)
    (hcolour : AlgebraicNormalForm.chainColour c a = AlgebraicNormalForm.chainColour c b)
    (hrank : AlgebraicNormalForm.chainRank c a ≤ AlgebraicNormalForm.chainRank c b) :
    ∃ ops : List (Op 3), runSteps (step (AlgebraicNormalForm.unrelatedTriple c)) ops a = some b := by
  obtain ⟨ops,hops⟩ :=
    AlgebraicNormalForm.exists_runMoves_eq_of_chainColour_eq hcolour hrank
  exact ⟨ops.map translateOp,(runSteps_translateOp c ops a).trans hops⟩

/-- info: 'Erdos1162.BinaryHeadFourChainCertificate.exists_generic_pair_path_of_same_colour_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_generic_pair_path_of_same_colour_rank_le

end Erdos1162.BinaryHeadFourChainCertificate

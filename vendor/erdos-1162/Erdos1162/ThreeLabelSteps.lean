module

public import Erdos1162.BinaryHeadThreeTopPaths
public import Erdos1162.PullbackDifferences
public import Erdos1162.TwoLayerRaising

/-! The step for three shear labels on two-layer monomials and on positions.

Fix three labels `λ = (λ_0, λ_1, λ_2)` of `Fin 16`. On a two-layer monomial `(ℓ, a)` the deletion
`d_i` and the target move keep the layer and move the index by the step on indices: `d_i` is legal
when `i ∈ S(a)` and gives `(ℓ, a \ i)`, and the target move is legal when `0 ∈ S(a)` and `3 ∉ S(a)`
and gives `(ℓ, t(a))`; the step on indices computes the shear target `t(a)` there as `a + 7`. The
shear `s_k` is legal when `ℓ` is upper and `S(λ_k)` is disjoint from `S(a)`, and gives
`(lower, a ∪ λ_k)`. An illegal move fails. The step on positions is the same map read through the
positions `p(ℓ, a)` of the thirty-two two-layer monomials. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

open TwoLayerMonomial BinaryHeadThreeTopPaths

/-- The step for three labels `λ` on two-layer monomials, a partial map: at `(ℓ, a)` the deletion
`d_i` and the target move keep the layer `ℓ` and move `a` by the step on indices, and the shear
`s_k` is legal when `ℓ` is upper and `S(λ_k) ∩ S(a) = ∅` and gives `(lower, a ∪ λ_k)`. An illegal
move gives `none`. -/
def labelStep (labels : Fin 3 → Fin 16) : HeadMove → TwoLayerMonomial → Option TwoLayerMonomial
  | .deletion i, (ℓ, a) => (headStep (.deletion i) a).map fun b => (ℓ, b)
  | .target, (ℓ, a) => (headStep .target a).map fun b => (ℓ, b)
  | .shear k, (ℓ, a) =>
    if ℓ = .upper ∧ Disjoint (digitSet (labels k)) (digitSet a) then
      some (.lower, digitUnion a (labels k))
    else none

variable {labels : Fin 3 → Fin 16}

/-- The step of a deletion for three labels: `d_i` gives `(ℓ, a \ i)` if `i ∈ S(a)` and fails
otherwise. -/
theorem labelStep_deletion (i : Fin 4) (ℓ : Layer) (a : Fin 16) :
    labelStep labels (.deletion i) (ℓ, a) =
      if i ∈ digitSet a then some (ℓ, digitErase a i) else none := by
  simp only [labelStep, headStep_deletion]
  split_ifs <;> rfl

/-- On its domain the step on indices computes the shear target: `a + 7 = t(a)` when `0 ∈ S(a)` and
`3 ∉ S(a)`, checked at every index. -/
private theorem extraTarget_eq_shearTarget :
    ∀ a : Fin 16, 0 ∈ digitSet a → 3 ∉ digitSet a → extraTarget a = shearTarget a := by
  decide +kernel

/-- The step of the target move for three labels: it gives `(ℓ, t(a))` if `0 ∈ S(a)` and
`3 ∉ S(a)`, and fails otherwise. -/
theorem labelStep_target (ℓ : Layer) (a : Fin 16) :
    labelStep labels .target (ℓ, a) =
      if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (ℓ, shearTarget a) else none := by
  simp only [labelStep, headStep_target]
  split_ifs with h
  · rw [extraTarget_eq_shearTarget a h.1 h.2]
    rfl
  · rfl

/-- The step of a shear for three labels: `s_k` gives `(lower, a ∪ λ_k)` if `ℓ` is upper and
`S(λ_k) ∩ S(a) = ∅`, and fails otherwise. -/
theorem labelStep_shear (k : Fin 3) (ℓ : Layer) (a : Fin 16) :
    labelStep labels (.shear k) (ℓ, a) =
      if ℓ = .upper ∧ Disjoint (digitSet (labels k)) (digitSet a) then
        some (.lower, digitUnion a (labels k))
      else none :=
  rfl

/-- The step for three labels `λ` on positions: it sends a move `o` and a position `x` to the
position of the step of `o` at the two-layer monomial at `x`, or fails with that step. -/
def labelPositionStep (labels : Fin 3 → Fin 16) (o : HeadMove) (x : Fin (16 + 16)) :
    Option (Fin (16 + 16)) :=
  (labelStep labels o (positionEquiv.symm x)).map position

/-- The step on positions at the position of `m` is the position of the step at `m`. -/
theorem labelPositionStep_position (o : HeadMove) (m : TwoLayerMonomial) :
    labelPositionStep labels o (position m) = (labelStep labels o m).map position := by
  rw [labelPositionStep, ← coe_positionEquiv, Equiv.symm_apply_apply]

end Erdos1162.AlgebraicNormalForm

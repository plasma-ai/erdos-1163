module

public import Erdos1162.AlgebraicNormalForm
public import Erdos1162.LeadingMonomials
public import Mathlib.Order.Antichain

/-! Label paths for the four top translations and the extra top shear. -/

set_option autoImplicit false

@[expose] public section

namespace Erdos1162.BinaryHeadThreeTopPaths

open AlgebraicNormalForm

/-- The leading mask after replacing the physical variable by variable three. -/
def extraTarget (a : Fin 16) : Fin 16 :=
  ⟨(a.val+7) % 16,Nat.mod_lt _ (by decide)⟩

/-- The eight moves on the indices of `𝔽₂⁴`: the deletion `d_i` of the variable `i`, the target
move, and the shear `s_k` for `k < 3`. -/
inductive HeadMove
  | deletion (i : Fin 4)
  | target
  | shear (k : Fin 3)
  deriving DecidableEq

/-- One move on an index, or `none` when it fails: `d_i` erases `i ∈ S(a)`, the target move
replaces variable `0` by variable `3` when `0 ∈ S(a)` and `3 ∉ S(a)`, and every shear fails. -/
def headStep : HeadMove → Fin 16 → Option (Fin 16)
  | .deletion i, a => if i ∈ digitSet a then some (digitErase a i) else none
  | .target, a => if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (extraTarget a) else none
  | .shear _, _ => none

@[simp] theorem headStep_deletion (i : Fin 4) (a : Fin 16) :
    headStep (.deletion i) a = if i ∈ digitSet a then some (digitErase a i) else none := rfl

@[simp] theorem headStep_target (a : Fin 16) :
    headStep .target a = if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (extraTarget a) else none :=
  rfl

@[simp] theorem headStep_shear (k : Fin 3) (a : Fin 16) : headStep (.shear k) a = none := rfl

/-- Run a word of moves from `x`, one move at a time, failing as soon as one move fails. -/
def runMoves {Z : Type*} (step : HeadMove → Z → Option Z) : List HeadMove → Z → Option Z
  | [], x => some x
  | o :: w, x => (step o x).bind (runMoves step w)

@[simp] theorem runMoves_nil {Z : Type*} (step : HeadMove → Z → Option Z) (x : Z) :
    runMoves step [] x = some x := rfl

@[simp] theorem runMoves_cons {Z : Type*} (step : HeadMove → Z → Option Z) (o : HeadMove)
    (w : List HeadMove) (x : Z) :
    runMoves step (o :: w) x = (step o x).bind (runMoves step w) := rfl

theorem run_append {A : Type} (step : HeadMove → A → Option A)
    (p q : List HeadMove) (a : A) :
    runMoves step (p ++ q) a = (runMoves step p a).bind (runMoves step q) := by
  induction p generalizing a with
  | nil => rfl
  | cons op p ih => cases h : step op a <;> simp [runMoves,h,ih]

/-- The one-layer raising order `a ⊵ b`: `S(b) ⊆ S(a)`, or `3 ∈ S(b)`, `0 ∉ S(b)` and
`(S(b) \ {3}) ∪ {0} ⊆ S(a)`. -/
def HeadRaises (a b : Fin 16) : Prop :=
  digitSet b ⊆ digitSet a ∨
    3 ∈ digitSet b ∧ 0 ∉ digitSet b ∧ insert 0 ((digitSet b).erase 3) ⊆ digitSet a

instance : DecidableRel HeadRaises := fun a b =>
  inferInstanceAs (Decidable (digitSet b ⊆ digitSet a ∨
    3 ∈ digitSet b ∧ 0 ∉ digitSet b ∧ insert 0 ((digitSet b).erase 3) ⊆ digitSet a))

/-- The deletion word of `(a, b)`: one deletion `d_i` for each `i ∈ S(a) \ S(b)`, in increasing
order of `i`. -/
def deletionWord (a b : Fin 16) : List HeadMove :=
  ((List.finRange 4).filter fun i => decide (i ∈ digitSet a ∧ i ∉ digitSet b)).map
    HeadMove.deletion

/-- Delete variables first, and apply the extra shear exactly when needed. -/
def topPath (a b : Fin 16) : List HeadMove :=
  if digitSet b ⊆ digitSet a then deletionWord a b
  else deletionWord a ⟨b.val-7,lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ ++ [.target]

/-- The path word of `(a, b)` runs from `a` to `b` whenever `a ⊵ b`. -/
theorem runMoves_topPath :
    ∀ a b : Fin 16, HeadRaises a b → runMoves headStep (topPath a b) a = some b := by
  decide +kernel

theorem topRel_refl : ∀ a : Fin 16, HeadRaises a a := by decide +kernel

theorem topRel_trans : ∀ a b c : Fin 16, HeadRaises a b → HeadRaises b c → HeadRaises a c := by
  decide +kernel

/-- The physical variable has weight two and all remaining variables have weight one. -/
def topWeight (a : Fin 16) : ℕ := (digitSet a).card + if a.val % 2 = 1 then 1 else 0

theorem topRel_weight_lt :
    ∀ a b : Fin 16, HeadRaises a b → b ≠ a → topWeight b < topWeight a := by
  decide +kernel

end Erdos1162.BinaryHeadThreeTopPaths

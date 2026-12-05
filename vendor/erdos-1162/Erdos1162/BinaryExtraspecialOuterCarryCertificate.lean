module

public import Erdos1162.BinaryExtraspecialOuterCarryWords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-!
# Square carries in the outer phi-zero augmentation

Gives annihilator rows `stateRows` and `radicalRows` for the phi-zero state and its augmentation in
the sixteen native point coordinates, and packs linear constraints on six generator offsets into
96-bit masks. A checked certificate expresses each radical condition on a square as a sum of
square-state and relator-radical constraints, so `square_carry_mem_pointRadical` shows that every
square carry lies in the augmentation under those constraints.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialOuterCarry

abbrev Vector := Fin 16 → ZMod 2
abbrev Offsets := Fin 6 → Vector

def scalar (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem scalar_xor : ∀ b c : Bool, scalar (b ^^ c) = scalar b + scalar c := by
  decide +kernel

/-- Annihilator rows of the phi-zero state in native point coordinates. -/
def stateRows : Fin 6 → BitVec 16 := ![255,771,42662,43690,12336,49344]

/-- Annihilator rows of its augmentation in the same point coordinates. -/
def radicalRows : Fin 10 → BitVec 16 := ![195,204,240,771,1542,2570,4626,8738,16962,33410]

def rowValue (mask : BitVec 16) (v : Vector) : ZMod 2 :=
  ∑ q, scalar (mask.getLsbD q.val) * v q

def pointState (v : Vector) : Prop := ∀ i, rowValue (stateRows i) v = 0

def pointRadical (v : Vector) : Prop := ∀ i, rowValue (radicalRows i) v = 0

private def coordinate (i : Fin 6) (q : Fin 16) : ℕ := 16 * i.val + q.val

private theorem coordinate_lt (i : Fin 6) (q : Fin 16) : coordinate i q < 96 := by
  unfold coordinate
  omega

private theorem coordinate_eq (u i : Fin 6) (v q : Fin 16) :
    coordinate u v = coordinate i q ↔ u = i ∧ v = q := by
  constructor
  · intro h
    unfold coordinate at h
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private def evaluate (mask : BitVec 96) (x : Offsets) : ZMod 2 :=
  ∑ i, ∑ q, scalar (mask.getLsbD (coordinate i q)) * x i q

private theorem evaluate_zero (x : Offsets) : evaluate 0 x = 0 := by
  simp [evaluate,scalar]

private theorem evaluate_xor (a b : BitVec 96) (x : Offsets) :
    evaluate (a ^^^ b) x = evaluate a x + evaluate b x := by
  simp [evaluate,BitVec.getLsbD_xor,scalar_xor,add_mul,Finset.sum_add_distrib]

private def singleton (i : Fin 6) (q : Fin 16) : BitVec 96 :=
  (1 : BitVec 96) <<< coordinate i q

private theorem singleton_bit (i u : Fin 6) (q v : Fin 16) :
    (singleton i q).getLsbD (coordinate u v) = decide (u = i ∧ v = q) := by
  have hb : decide (u = i ∧ v = q) = decide (coordinate u v = coordinate i q) := by
    simp [coordinate_eq]
  rw [singleton,BitVec.getLsbD_shiftLeft,hb]
  change (decide (coordinate u v < 96) && !decide (coordinate u v < coordinate i q) &&
    (1#96).getLsbD (coordinate u v - coordinate i q)) = decide (coordinate u v = coordinate i q)
  rw [BitVec.getLsbD_one]
  by_cases h : coordinate u v < coordinate i q
  · simp [h,ne_of_lt h]
  · have hz : coordinate u v - coordinate i q = 0 ↔ coordinate u v = coordinate i q := by
      omega
    simp [h,hz,coordinate_lt]

private theorem evaluate_singleton (i : Fin 6) (q : Fin 16) (x : Offsets) :
    evaluate (singleton i q) x = x i q := by
  unfold evaluate
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single q]
    · simp [singleton_bit,scalar]
    · intro v _ hv
      simp [singleton_bit,scalar,hv]
    · simp
  · intro u _ hu
    simp [singleton_bit,scalar,hu]
  · simp

private def wordMask : List (Fin 6 × Bool) → Fin 16 → BitVec 96
  | [], _ => 0
  | a :: t, q => wordMask t q ^^^ singleton a.1 (letterPoint a (wordPoint t q))

private theorem evaluate_wordMask (w : List (Fin 6 × Bool)) (x : Offsets) (q : Fin 16) :
    evaluate (wordMask w q) x = signedOffset w x q := by
  induction w with
  | nil => simpa [wordMask,signedOffset] using evaluate_zero x
  | cons a t ih =>
    simp only [wordMask,evaluate_xor,ih,evaluate_singleton,signedOffset]

private def xorSum (masks : List (BitVec 96)) : BitVec 96 :=
  masks.foldr (· ^^^ ·) 0

private theorem evaluate_xorSum (masks : List (BitVec 96)) (x : Offsets) :
    evaluate (xorSum masks) x = (masks.map fun mask => evaluate mask x).sum := by
  induction masks with
  | nil => exact evaluate_zero x
  | cons m ms ih =>
    change evaluate (m ^^^ xorSum ms) x = evaluate m x + (ms.map fun mask => evaluate mask x).sum
    rw [evaluate_xor,ih]

private def coefficient (w : List (Fin 6 × Bool)) (row : BitVec 16) : BitVec 96 :=
  xorSum ((List.finRange 16).map fun q => if row.getLsbD q.val then wordMask w q else 0)

private theorem evaluate_coefficient (w : List (Fin 6 × Bool)) (row : BitVec 16) (x : Offsets) :
    evaluate (coefficient w row) x = rowValue row (signedOffset w x) := by
  have h (q : Fin 16) :
      evaluate (if row.getLsbD q.val then wordMask w q else 0) x =
        scalar (row.getLsbD q.val) * signedOffset w x q := by
    cases row.getLsbD q.val
    · simp only [scalar,Bool.false_eq_true,ite_false,evaluate_zero,zero_mul]
    · simp only [scalar,ite_true,one_mul,evaluate_wordMask]
  calc
    _ = ((List.finRange 16).map (fun q => scalar (row.getLsbD q.val) * signedOffset w x q)).sum := by
      rw [coefficient,evaluate_xorSum,List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun q _ => h q))
    _ = _ := (Fin.sum_univ_def _).symm

/-- An input constraint: a state row of a square, or a radical row of a relator. -/
private abbrev Input := (Fin 6 × Fin 6) ⊕ (Fin 55 × Fin 10)

private def inputMask : Input → BitVec 96
  | .inl (j,k) => coefficient (squareWord j) (stateRows k)
  | .inr (r,k) => coefficient (relatorLetters r) (radicalRows k)

/-- For each square and radical row, the inputs whose coefficients sum to its coefficient. -/
private def support : Fin 6 → Fin 10 → List Input :=
  ![
    ![[.inr (14,2), .inr (37,9)], [.inr (14,2), .inr (37,5), .inr (37,9)], [], [], [], [], [],
      [], [], []],
    ![[.inr (14,1), .inr (33,9), .inr (36,1)],
      [.inr (33,9), .inr (36,1), .inr (37,5), .inr (37,9)],
      [.inr (14,1), .inr (33,9), .inr (36,1)], [], [], [], [], [], [], []],
    ![[.inr (5,2)], [.inr (5,2)], [], [.inr (29,5), .inr (49,9)], [],
      [.inr (29,5), .inr (49,9)],
      [.inr (5,7), .inr (5,9), .inr (29,5), .inr (29,7), .inr (29,9), .inr (49,9)],
      [.inr (5,7), .inr (5,9), .inr (29,5), .inr (49,9)],
      [.inr (5,7), .inr (5,9), .inr (29,5), .inr (29,7), .inr (29,9), .inr (49,9)],
      [.inr (5,7), .inr (5,9), .inr (29,5), .inr (49,9)]],
    ![[.inr (5,1)], [], [.inr (5,1)], [.inr (25,7)], [.inr (5,7), .inr (25,7), .inr (29,7)],
      [.inr (5,7), .inr (25,5), .inr (25,7), .inr (29,7), .inr (49,9)], [], [.inr (25,7)],
      [.inr (5,7), .inr (25,7), .inr (29,7)],
      [.inr (5,7), .inr (25,5), .inr (25,7), .inr (29,7), .inr (49,9)]],
    ![[], [], [], [], [.inr (11,1)], [.inr (11,1)], [.inr (11,1), .inr (21,9), .inr (49,9)],
      [.inr (11,1), .inr (21,9), .inr (49,9)], [], []],
    ![[], [], [], [], [.inr (10,1)], [.inr (10,1)], [], [],
      [.inr (10,1), .inr (17,5), .inr (17,9)], [.inr (10,1), .inr (17,5), .inr (17,9)]]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_checked : ∀ (i : Fin 6) (j : Fin 10),
    coefficient (squareWord i) (radicalRows j) = xorSum ((support i j).map inputMask) := by
  decide +kernel

private theorem sum_inputMask_zero (indices : List Input) (x : Offsets)
    (hx : ∀ i, evaluate (inputMask i) x = 0) :
    evaluate (xorSum (indices.map inputMask)) x = 0 := by
  induction indices with
  | nil => exact evaluate_zero x
  | cons i indices ih =>
    change evaluate (inputMask i ^^^ xorSum (indices.map inputMask)) x = 0
    rw [evaluate_xor,hx,ih,zero_add]

/-- Every square carry lies in the native phi-zero augmentation under the square-state
and derived-relator constraints. The certificate checks packed coefficient identities. -/
theorem square_carry_mem_pointRadical (x : Offsets)
    (hsquare : ∀ i, pointState (signedOffset (squareWord i) x))
    (hrelator : ∀ r, pointRadical (signedOffset (relatorLetters r) x)) :
    ∀ i, pointRadical (signedOffset (squareWord i) x) := by
  have hin (i : Input) : evaluate (inputMask i) x = 0 := by
    rcases i with ⟨j,k⟩ | ⟨r,k⟩
    · simpa only [inputMask,evaluate_coefficient] using hsquare j k
    · simpa only [inputMask,evaluate_coefficient] using hrelator r k
  intro i j
  rw [← evaluate_coefficient,certificate_checked]
  exact sum_inputMask_zero _ x hin

/-- info: 'Erdos1162.ExtraspecialOuterCarry.square_carry_mem_pointRadical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_carry_mem_pointRadical

end Erdos1162.ExtraspecialOuterCarry

module

public import Erdos1162.BinaryRegularOuterCarry
public import Erdos1162.BinaryExtraspecialOuterCarryWords
public import Erdos1162.BinaryPairFrameReorientation
import Mathlib.Tactic

/-!
# Lifts of the regular outer carry generators

For outer coordinates on sixteen blocks and lifts `u j` of the six affine flip generators, the top
action and displacement of a signed lift word are the computed `wordPoint` and `wordOffset`
(`regularOuterTop_evalSignedWord`, `regularOuterOffset_evalSignedWord`), and each of the twenty-two
relators and each square of a lift lies in the block kernel (`regularOuterRelator_mem_ker`,
`regularOuterSquare_mem_ker`).
-/

public section

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

open RegularOuterCarry

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  (u : Fin 6 → U) (hu : ∀ j q, F.blockPerm (u j) q = affineFlipGenerator j q)

include hu in
private theorem regularOuterTop_inv_lift (j : Fin 6) : F.blockPerm (u j)⁻¹ = F.blockPerm (u j) := by
  rw [map_inv]
  have h : F.blockPerm (u j) * F.blockPerm (u j) = 1 := by
    apply Equiv.ext
    intro q
    rw [Perm.mul_apply,hu,hu,generator_involution]
    rfl
  exact (eq_inv_of_mul_eq_one_right h).symm

include hu in
private theorem regularOuterTop_letter (a : Letter) (q : Fin 16) :
    F.blockPerm (if a.2 then u a.1 else (u a.1)⁻¹) q = affineFlipGenerator a.1 q := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.blockPerm (u j)⁻¹ q = _
    rw [F.regularOuterTop_inv_lift u hu j]
    exact hu j q
  · exact hu j q

include hu in
private theorem regularOuterOffset_letter (a : Letter) (q : Fin 16) :
    F.displacement (if a.2 then u a.1 else (u a.1)⁻¹) q =
      F.displacement (u a.1) (if a.2 then q else affineFlipGenerator a.1 q) := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.displacement (u j)⁻¹ q = F.displacement (u j) (affineFlipGenerator j q)
    have h := F.displacement_mul (u j) (u j)⁻¹ q
    rw [mul_inv_cancel,F.offset_one,F.regularOuterTop_inv_lift u hu j,hu] at h
    exact (show ∀ a b : ZMod 2, 0=a+b → a=b by decide +kernel) _ _ h
  · rfl

include hu in
/-- The original top action of a signed lift word is its computed point map. -/
theorem regularOuterTop_evalSignedWord (l : Word) (q : Fin 16) :
    F.blockPerm (ExtraspecialOuterCarry.evalSignedWord u l) q = wordPoint l q := by
  induction l with
  | nil =>
    change F.blockPerm 1 q = q
    rw [map_one]
    rfl
  | cons a t ih =>
    rw [ExtraspecialOuterCarry.evalSignedWord,map_mul,Perm.mul_apply,F.regularOuterTop_letter u hu,ih]
    rfl

include hu in
/-- The binary offset of a signed word is the regular checked offset recurrence
in the same actual physical frame. -/
theorem regularOuterOffset_evalSignedWord (l : Word) (q : Fin 16) :
    F.displacement (ExtraspecialOuterCarry.evalSignedWord u l) q =
      wordOffset l (packSourceOffsets fun j => F.displacement (u j)) q := by
  induction l with
  | nil => exact congrFun F.offset_one q
  | cons a t ih =>
    rw [ExtraspecialOuterCarry.evalSignedWord,F.displacement_mul,ih,F.regularOuterOffset_letter u hu a,
      F.regularOuterTop_evalSignedWord u hu]
    change _ = wordOffset t (packSourceOffsets fun j => F.displacement (u j)) q +
      packSourceOffsets (fun j => F.displacement (u j)) (letterCoordinate a (wordPoint t q))
    rw [packSourceOffsets_letterCoordinate]

include hu in
theorem regularOuterRelator_mem_ker (r : Fin 22) :
    ExtraspecialOuterCarry.evalSignedWord u (relator r).letters ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker]
  ext q
  rw [F.regularOuterTop_evalSignedWord u hu,wordPoint_relator_letters]
  rfl

include hu in
theorem regularOuterSquare_mem_ker (j : Fin 6) : (u j)^2 ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker,pow_two,map_mul]
  ext q
  rw [Perm.mul_apply,hu,hu,generator_involution]
  rfl

end Erdos1162.CyclicBlockCoordinates

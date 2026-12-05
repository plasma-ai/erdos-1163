module

public import Erdos1162.BinaryExtraspecialCarryWords
public import Erdos1162.ElementaryEightOffsetCarry

/-!
# Evaluating carry words in lifts to an eight-block action

For four elements of `U` lifting the carry generators to an eight-block pair action, the block
permutation of an evaluated signed word follows `carryPoint` and its displacement follows the linear
carry map `carryOffsets` (`top_evalCarryLetters`, `offset_evalCarryLetters`). The relator words and
squares lie in the block kernel, with displacements given by `carryOffsets` (`bits_carryRelator`,
`bits_carrySquare`).
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialBinaryModule TreeSylowEight

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

variable (u : Fin 4 → U)
  (hu : ∀ j, F.blockPerm (u j) = action (word (carryGenerator j)))

include hu in
theorem top_square_mem_ker (j : Fin 4) : (u j)^2 ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker,map_pow,hu]
  exact carryGenerator_square j

include hu in
private theorem top_inv_lift (j : Fin 4) : F.blockPerm (u j)⁻¹ = F.blockPerm (u j) := by
  rw [map_inv]
  have h : F.blockPerm (u j) * F.blockPerm (u j) = 1 := by
    rw [← pow_two,hu]
    exact carryGenerator_square j
  exact (eq_inv_of_mul_eq_one_right h).symm

include hu in
private theorem top_signed_carry_letter (a : Fin 4 × Bool) :
    F.blockPerm (if a.2 then u a.1 else (u a.1)⁻¹) = action (word (carryGenerator a.1)) := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.blockPerm (u j)⁻¹ = _
    rw [F.top_inv_lift u hu j,hu]
  · exact hu j

include hu in
private theorem offset_signed_carry_letter (a : Fin 4 × Bool) (i : Fin 8) :
    F.displacement (if a.2 then u a.1 else (u a.1)⁻¹) i =
      F.displacement (u a.1) (carryLetterPoint a i) := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.displacement (u j)⁻¹ i = F.displacement (u j) (bitAction (carryGenerator j) i)
    rw [F.displacement_inv,← map_inv F.blockPerm,F.top_inv_lift u hu j,hu,
      action_word_eq_bitAction,ZMod.neg_eq_self_mod_two]
  · rfl

include hu in
theorem top_evalCarryLetters (l : List (Fin 4 × Bool)) (i : Fin 8) :
    F.blockPerm (evalCarryLetters u l) i = carryPoint l i := by
  induction l with
  | nil =>
    change F.blockPerm 1 i = i
    rw [map_one]
    rfl
  | cons a t ih =>
    obtain ⟨j,s⟩ := a
    rw [evalCarryLetters,map_mul,Perm.mul_apply,F.top_signed_carry_letter u hu (j,s),
      ih,action_word_eq_bitAction]
    rfl

include hu in
theorem offset_evalCarryLetters (l : List (Fin 4 × Bool)) (i : Fin 8) :
    F.displacement (evalCarryLetters u l) i = carryOffsets l (fun j => F.displacement (u j)) i := by
  induction l with
  | nil => exact congrFun F.displacement_one i
  | cons a t ih =>
    rw [evalCarryLetters,F.displacement_mul,ih,F.offset_signed_carry_letter u hu a,
      F.top_evalCarryLetters u hu]
    rfl

include hu in
theorem carryRelator_mem_ker (r : Fin 11) : evalCarryLetters u (carryRelator r) ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker]
  ext i
  rw [F.top_evalCarryLetters u hu,carryPoint_relator]
  rfl

include hu in
theorem bits_carryRelator (r : Fin 11) :
    F.displacement (⟨evalCarryLetters u (carryRelator r),F.carryRelator_mem_ker u hu r⟩ :
      F.blockKernel) =
      carryOffsets (carryRelator r) (fun j => F.displacement (u j)) :=
  funext (F.offset_evalCarryLetters u hu (carryRelator r))

include hu in
theorem bits_carrySquare (j : Fin 4) :
    F.displacement (⟨(u j)^2,F.top_square_mem_ker u hu j⟩ : F.blockKernel) =
      carryOffsets (squareLetters j) (fun i => F.displacement (u i)) := by
  funext i
  have h := F.offset_evalCarryLetters u hu (squareLetters j) i
  rwa [show evalCarryLetters u (squareLetters j) = (u j)^2 by
    rw [pow_two]; simp [squareLetters,evalCarryLetters]] at h

end Erdos1162.CyclicBlockCoordinates

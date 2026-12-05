module

public import Erdos1162.BinaryExtraspecialOuterCarryWords
public import Erdos1162.CyclicBlockCoordinateExistence

/-!
# Lifts of the six outer carry involutions

For outer coordinates `F` on sixteen blocks and lifts `u j` with `F.blockPerm (u j) = generators j`,
each square `(u j)^2` and each of the fifty-five relators evaluated in the signed lifts lies in the
outer kernel (`outerCarrySquare_mem_ker`, `outerCarryRelator_mem_ker`). The top action and
displacement of a signed lift word are the computed `wordPoint` and `signedOffset`
(`outerTop_evalSignedWord`, `outerOffset_evalSignedWord`), which gives the displacements of the
relators and squares (`bits_outerCarryRelator`, `bits_outerCarrySquare`).
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialOuterCarry

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

private theorem outerOffset_inv (u : U) (q : Fin 16) :
    F.displacement u⁻¹ q = F.displacement u (F.blockPerm u⁻¹ q) := by
  have h := F.displacement_mul u u⁻¹ q
  rw [mul_inv_cancel,F.displacement_one] at h
  exact (show ∀ a b : ZMod 2, 0 = a + b → a = b by decide +kernel) _ _ h

variable (u : Fin 6 → U) (hu : ∀ j, F.blockPerm (u j) = generators j)

include hu in
/-- Each original lift of a canonical involution squares into the outer kernel. -/
theorem outerCarrySquare_mem_ker (j : Fin 6) : (u j)^2 ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker,map_pow,hu]
  exact generators_square j

include hu in
private theorem outerTop_inv_lift (j : Fin 6) : F.blockPerm (u j)⁻¹ = F.blockPerm (u j) := by
  rw [map_inv]
  have h : F.blockPerm (u j) * F.blockPerm (u j) = 1 := by
    rw [← pow_two,hu]
    exact generators_square j
  exact (eq_inv_of_mul_eq_one_right h).symm

include hu in
private theorem outerTop_signed_letter (a : Letter) :
    F.blockPerm (if a.2 then u a.1 else (u a.1)⁻¹) = generators a.1 := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.blockPerm (u j)⁻¹ = _
    rw [F.outerTop_inv_lift u hu j,hu]
  · exact hu j

include hu in
private theorem outerOffset_signed_letter (a : Letter) (q : Fin 16) :
    F.displacement (if a.2 then u a.1 else (u a.1)⁻¹) q = F.displacement (u a.1) (letterPoint a q) := by
  obtain ⟨j,s⟩ := a
  cases s
  · change F.displacement (u j)⁻¹ q = F.displacement (u j) (generatorImages j q)
    rw [F.outerOffset_inv,F.outerTop_inv_lift u hu j,hu]
    rfl
  · rfl

include hu in
/-- The computed top word is the action of the actual signed lift word. -/
theorem outerTop_evalSignedWord (l : List Letter) (q : Fin 16) :
    F.blockPerm (evalSignedWord u l) q = wordPoint l q := by
  induction l with
  | nil =>
    change F.blockPerm 1 q = q
    rw [map_one]
    rfl
  | cons a t ih =>
    obtain ⟨j,s⟩ := a
    rw [evalSignedWord,map_mul,Perm.mul_apply,F.outerTop_signed_letter u hu (j,s),ih]
    rfl

include hu in
/-- The source-coordinate offset of the actual signed lift word is the computed signed offset. -/
theorem outerOffset_evalSignedWord (l : List Letter) (q : Fin 16) :
    F.displacement (evalSignedWord u l) q = signedOffset l (fun j => F.displacement (u j)) q := by
  induction l with
  | nil => exact congrFun F.displacement_one q
  | cons a t ih =>
    rw [evalSignedWord,F.displacement_mul,ih,F.outerOffset_signed_letter u hu a,
      F.outerTop_evalSignedWord u hu]
    rfl

include hu in
/-- Each relator in `relatorWords` lifts to the outer kernel. -/
theorem outerCarryRelator_mem_ker (r : Fin 55) : evalSignedWord u (relatorLetters r) ∈ F.blockKernel := by
  rw [MonoidHom.mem_ker]
  ext q
  rw [F.outerTop_evalSignedWord u hu,wordPoint_relatorLetters]
  rfl

include hu in
theorem bits_outerCarryRelator (r : Fin 55) :
    F.displacement (⟨evalSignedWord u (relatorLetters r), F.outerCarryRelator_mem_ker u hu r⟩ :
      F.blockKernel) =
      signedOffset (relatorLetters r) (fun j => F.displacement (u j)) :=
  funext (F.outerOffset_evalSignedWord u hu (relatorLetters r))

include hu in
theorem bits_outerCarrySquare (j : Fin 6) :
    F.displacement (⟨(u j)^2, F.outerCarrySquare_mem_ker u hu j⟩ : F.blockKernel) =
      signedOffset (squareWord j) (fun i => F.displacement (u i)) := by
  funext q
  have h := F.outerOffset_evalSignedWord u hu (squareWord j) q
  rwa [show evalSignedWord u (squareWord j) = (u j)^2 by
    rw [pow_two]; simp [squareWord,evalSignedWord]] at h

end Erdos1162.CyclicBlockCoordinates

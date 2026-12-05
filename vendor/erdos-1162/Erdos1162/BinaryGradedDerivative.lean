module

public import Erdos1162.BinaryQuadraticRigidity
import Mathlib.Tactic

/-!
# Graded leading coordinates of binary derivatives

Reorders the sixteen squarefree coefficients of a function of four binary digits by increasing
degree (`gradedOrder`) and defines the graded coordinates of functions on a labelled sixteen-point
set (`gradedCoordinates`, injective). A derivative along a digit of the leading monomial removes
that digit from the leading coordinate, so when the group supplies all four digit translations,
every monomial below a leading monomial is the leading coordinate of some vector in the translate
span (`exists_leading_translate_of_below`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.BinaryQuadraticRigidity

open AlgebraicNormalForm (digitSet)
open AlgebraicNormalForm
open BinaryPermutationGeneration

private def derivativeValues (i : Fin 4) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun v b := if i ∈ digitSet b then 0 else v (translate b i)
  map_add' := by
    intro v w
    funext b
    by_cases hi : i ∈ digitSet b <;> simp [hi]
  map_smul' := by
    intro r v
    funext b
    by_cases hi : i ∈ digitSet b <;> simp [hi]

private theorem derivative_column : ∀ (i : Fin 4) (a b : Fin 16),
    ((if i ∈ digitSet a then Pi.single (digitErase a i) (1 : ZMod 2) else 0) : Fin 16 → ZMod 2) b =
      derivativeValues i (Pi.single a 1) b := by decide +kernel

private theorem derivative_apply (i : Fin 4) (v : Fin 16 → ZMod 2) (b : Fin 16) :
    derivative i v b = if i ∈ digitSet b then 0 else v (translate b i) := by
  let f := moebiusTransform v
  have hshift :
      (∑ a : Fin 16, f (translate a i) * monomialFunction (digitSet a) b) =
        ∑ a : Fin 16, f a * monomialFunction (digitSet (translate a i)) b := by
    exact Fintype.sum_bijective (fun a => translate a i) (translate_bijective i) _ _
      (fun a => by rw [translate_translate])
  have hentry : ∀ (j : Fin 4) (a c : Fin 16),
      monomialFunction (digitSet (translate a j)) c - monomialFunction (digitSet a) c =
        if j ∈ digitSet c then 0 else monomialFunction (digitSet a) (translate c j) := by
    decide +kernel
  change moebiusTransform (translation i f - f) b = _
  rw [map_sub, Pi.sub_apply, moebiusTransform_apply, moebiusTransform_apply]
  simp only [translation_apply]
  rw [hshift, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, hentry i]
  split_ifs
  · simp
  · change moebiusTransform (moebiusTransform v) (translate b i) = v (translate b i)
    rw [moebiusTransform_moebiusTransform]

private def removeGraded (i : Fin 4) (a : Fin 16) : Fin 16 :=
  gradedMask.symm (digitErase (gradedMask a) i)

private def insertGraded (i : Fin 4) (a : Fin 16) : Fin 16 :=
  gradedMask.symm (translate (gradedMask a) i)

private theorem insert_remove_graded : ∀ (i : Fin 4) (a : Fin 16),
    i ∈ digitSet (gradedMask a) →
    i ∉ digitSet (gradedMask (removeGraded i a)) ∧ insertGraded i (removeGraded i a) = a := by
  decide +kernel

private theorem lt_insert_graded : ∀ (i : Fin 4) (a b : Fin 16),
    i ∈ digitSet (gradedMask a) → removeGraded i a < b → i ∉ digitSet (gradedMask b) →
    a < insertGraded i b := by decide +kernel

private theorem exists_removal_between : ∀ a b : Fin 16,
    Below b a → b ≠ a → ∃ i : Fin 4,
      i ∈ digitSet (gradedMask a) ∧ removeGraded i a < a ∧ Below b (removeGraded i a) := by
  decide +kernel

/-- Reindex coefficient functions by increasing degree, preserving the
monomial value attached to every original mask. -/
def gradedOrder : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun v a := v (gradedMask a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem derivative_has_graded_leading (i : Fin 4) (v : Fin 16 → ZMod 2) (a : Fin 16)
    (hv : IsLeadingCoordinate gradedOrder v a) (hi : i ∈ digitSet (gradedMask a)) :
    IsLeadingCoordinate gradedOrder (derivative i v) (removeGraded i a) := by
  have hd (b : Fin 16) : gradedOrder (derivative i v) b =
      if i ∈ digitSet (gradedMask b) then 0 else gradedOrder v (insertGraded i b) := by
    change derivative i v (gradedMask b) =
      if i ∈ digitSet (gradedMask b) then 0 else v (gradedMask (insertGraded i b))
    rw [derivative_apply]
    simp only [insertGraded, Equiv.apply_symm_apply]
  constructor
  · obtain ⟨hno, he⟩ := insert_remove_graded i a hi
    rw [hd, ite_eq_right hno, he]
    exact hv.1
  · intro b hb
    rw [hd]
    split_ifs with hbit
    · rfl
    · exact hv.2 (lt_insert_graded i a b hi hb hbit)

/-- View the original function on the actual sixteen Boolean labels. -/
def labelledRow {I : Type*} (e : I ≃ Fin 16) : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun v x := v (e.symm x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The graded squarefree coefficients of a function on the original points. -/
def gradedCoordinates {I : Type*} (e : I ≃ Fin 16) : (I → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  gradedOrder.comp (moebiusTransform.comp (labelledRow e))

theorem gradedCoordinates_injective {I : Type*} (e : I ≃ Fin 16) :
    Function.Injective (gradedCoordinates e) := by
  intro u v huv
  have hvalue : moebiusTransform (labelledRow e u) = moebiusTransform (labelledRow e v) := by
    funext x
    obtain ⟨a, rfl⟩ := gradedMask.surjective x
    simpa only [gradedCoordinates, LinearMap.comp_apply, gradedOrder, LinearMap.coe_mk,
      AddHom.coe_mk] using congrFun huv a
  have hrow := moebiusTransform_involutive.injective hvalue
  funext x
  have hx := congrFun hrow (e x)
  change u (e.symm (e x)) = v (e.symm (e x)) at hx
  simpa only [Equiv.symm_apply_apply] using hx

private theorem coordinates_shift_sub {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16) (i : Fin 4) (g : G)
    (hg : ∀ j : Fin 16, g⁻¹ • e.symm j = e.symm (translate j i)) (v : I → ZMod 2) :
    gradedCoordinates e (shift g v - v) = gradedOrder (derivative i (moebiusTransform (labelledRow e v))) := by
  have hrow : labelledRow e (shift g v - v) = translation i (labelledRow e v) - labelledRow e v := by
    funext j
    change v (g⁻¹ • e.symm j) - v (e.symm j) = v (e.symm (translate j i)) - v (e.symm j)
    rw [hg]
  have hEE : moebiusTransform (moebiusTransform (labelledRow e v)) = labelledRow e v := moebiusTransform_involutive _
  simp only [gradedCoordinates, derivative, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, hEE, hrow]

/-- Every downward support move comes from differences of actual group
translates, so the resulting leading row lies in the original seed span. -/
theorem exists_leading_translate_of_below {G I : Type*} [Group G] [MulAction G I]
    (e : I ≃ Fin 16)
    (htranslations : ∀ i : Fin 4, ∃ u : G, ∀ j : Fin 16,
      u⁻¹ • e.symm j = e.symm (translate j i))
    (v : I → ZMod 2) (a b : Fin 16) (hab : Below b a)
    (ha : IsLeadingCoordinate (gradedCoordinates e) v a) :
    ∃ w ∈ translateSpan G v, IsLeadingCoordinate (gradedCoordinates e) w b := by
  suffices h : ∀ n : ℕ, ∀ c : Fin 16, c.val = n → ∀ w ∈ translateSpan G v,
      IsLeadingCoordinate (gradedCoordinates e) w c → Below b c →
      ∃ w' ∈ translateSpan G v, IsLeadingCoordinate (gradedCoordinates e) w' b from
    h a.val a rfl v (mem_translateSpan_self G v) ha hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hc w hw hcLead hbc
    by_cases hEq : b = c
    · exact ⟨w, hw, by simpa only [hEq] using hcLead⟩
    · obtain ⟨i, hi, hlt, hbelow⟩ := exists_removal_between c b hbc hEq
      obtain ⟨g, hg⟩ := htranslations i
      have hlead : IsLeadingCoordinate gradedOrder (moebiusTransform (labelledRow e w)) c := by
        simpa only [IsLeadingCoordinate, gradedCoordinates, LinearMap.comp_apply] using hcLead
      have hder := derivative_has_graded_leading i _ c hlead hi
      have hnew : IsLeadingCoordinate (gradedCoordinates e) (shift g w - w) (removeGraded i c) := by
        simpa only [IsLeadingCoordinate, coordinates_shift_sub e i g hg w] using hder
      exact ih (removeGraded i c).val (by omega) (removeGraded i c) rfl
        (shift g w - w) (shift_sub_mem_translateSpan G v g hw) hnew hbelow

end Erdos1162.BinaryQuadraticRigidity

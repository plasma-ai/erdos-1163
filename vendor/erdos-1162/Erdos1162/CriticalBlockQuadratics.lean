module

public import Erdos1162.DihedralBlock
public import Erdos1162.ExtraspecialBlock
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Square forms of the dihedral and extraspecial blocks

Defines the quadratic forms `dihedralBlockQuadratic x = x₀x₁` on `𝔽₂²` and
`extraspecialBlockQuadratic x = x₀x₂ + x₁x₃` on `𝔽₂⁴`, whose polar forms are nonsingular. For the
dihedral block and the extraspecial block, the quotient kernel is central and contains a flip of
order two, and the square of each element is the flip raised to the quadratic form of its quotient
image (`dihedralBlock_square`, `extraspecialBlock_square`).
-/

@[expose] public section

namespace Erdos1162

/-- The square form in the pair-swap and total-flip coordinates. -/
def dihedralBlockQuadratic : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.proj 0 1

/-- The square form in the original translation and shear coordinates. -/
def extraspecialBlockQuadratic : QuadraticForm (ZMod 2) (Fin 4 → ZMod 2) :=
  QuadraticMap.proj 0 2 + QuadraticMap.proj 1 3

@[simp] theorem dihedralBlockQuadratic_apply (x : Fin 2 → ZMod 2) :
    dihedralBlockQuadratic x = x 0 * x 1 := rfl

@[simp] theorem extraspecialBlockQuadratic_apply (x : Fin 4 → ZMod 2) :
    extraspecialBlockQuadratic x = x 0 * x 2 + x 1 * x 3 := rfl

theorem dihedralBlockQuadratic_polar (x y : Fin 2 → ZMod 2) :
    dihedralBlockQuadratic.polarBilin x y = x 0*y 1+x 1*y 0 := by
  simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,
    dihedralBlockQuadratic_apply,Pi.add_apply]
  ring

theorem extraspecialBlockQuadratic_polar (x y : Fin 4 → ZMod 2) :
    extraspecialBlockQuadratic.polarBilin x y = x 0*y 2+x 2*y 0+x 1*y 3+x 3*y 1 := by
  simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,
    extraspecialBlockQuadratic_apply,Pi.add_apply]
  ring

theorem dihedralBlockQuadratic_nonsingular : dihedralBlockQuadratic.polarBilin.SeparatingLeft := by
  intro x hx
  simp only [dihedralBlockQuadratic_polar] at hx
  funext i
  fin_cases i
  · simpa using hx ![0,1]
  · simpa using hx ![1,0]

theorem extraspecialBlockQuadratic_nonsingular : extraspecialBlockQuadratic.polarBilin.SeparatingLeft := by
  intro x hx
  simp only [extraspecialBlockQuadratic_polar] at hx
  have h₀₂ : x 0+x 2 = 0 := by simpa using hx ![1,0,1,0]
  have h₂₃ : x 2+x 3 = 0 := by simpa using hx ![1,1,0,0]
  have h₁₃ : x 1+x 3 = 0 := by simpa using hx ![0,1,0,1]
  have h₃ : x 3 = 0 := by simpa [h₀₂] using hx ![1,1,1,0]
  have h₂ : x 2 = 0 := by simpa [h₃] using h₂₃
  have h₁ : x 1 = 0 := by simpa [h₃] using h₁₃
  have h₀ : x 0 = 0 := by simpa [h₂] using h₀₂
  funext i
  fin_cases i <;> assumption

/-- The nonidentity kernel element on the original four labelled points. -/
def dihedralBlockFlip : dihedralBlock := ⟨squareFlip,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

section DihedralFiniteChecks

local instance (g : Equiv.Perm (Fin 4)) : Decidable (g ∈ dihedralBlock) :=
  decidable_of_iff' _ Subgroup.mem_centralizer_singleton_iff

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

local instance : Fintype dihedralBlock :=
  inferInstanceAs (Fintype {g : Equiv.Perm (Fin 4) // g ∈ dihedralBlock})

theorem dihedralBlockFlip_mem_ker : dihedralBlockFlip ∈ dihedralBlockQuotient.ker := by
  change dihedralPairBits squareFlip = 1
  decide +kernel

theorem dihedralBlockFlip_ne_one : dihedralBlockFlip ≠ 1 := by
  intro h
  exact (by decide +kernel : squareFlip ≠ 1) (congrArg Subtype.val h)

theorem dihedralBlockFlip_sq : dihedralBlockFlip^2 = 1 := by
  apply Subtype.ext
  change squareFlip^2 = 1
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem dihedralBlockQuotient_mem_ker (g : dihedralBlock) :
    g ∈ dihedralBlockQuotient.ker ↔ g = 1 ∨ g = dihedralBlockFlip := by
  revert g
  change ∀ g : dihedralBlock, dihedralPairBits g.val = 1 ↔ g = 1 ∨ g = dihedralBlockFlip
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- The square of the actual dihedral permutation is the flip raised to its
quadratic value in the original quotient. -/
theorem dihedralBlock_square (g : dihedralBlock) :
    g^2 = dihedralBlockFlip^(dihedralBlockQuadratic (dihedralBlockQuotient g).toAdd).val := by
  apply Subtype.ext
  revert g
  change ∀ g : dihedralBlock, g.val^2 = squareFlip^
    (((dihedralPairBits g.val).toAdd 0)*((dihedralPairBits g.val).toAdd 1)).val
  decide +kernel

end DihedralFiniteChecks

theorem dihedralBlockQuotient_ker_central : dihedralBlockQuotient.ker ≤ Subgroup.center dihedralBlock := by
  intro g hg
  rcases (dihedralBlockQuotient_mem_ker g).mp hg with rfl | rfl
  · exact Subgroup.one_mem _
  · rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    exact Subgroup.mem_centralizer_singleton_iff.mp h.property

/-- The original central flip on the eight standard labels. -/
def extraspecialBlockFlip : ExtraspecialBlock.finBlock :=
  ExtraspecialBlock.relabel (ExtraspecialBlock.element 0 1)

private theorem extraspecialElement_zero_zero : ExtraspecialBlock.element 0 0 = 1 :=
  Subtype.ext ExtraspecialBlock.perm_zero

private theorem extraspecialElement_zero_pow (a : ZMod 2) :
    ExtraspecialBlock.element 0 a = (ExtraspecialBlock.element 0 1)^a.val := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl
  · rw [show (0:ZMod 2).val = 0 by decide,pow_zero]
    exact extraspecialElement_zero_zero
  · rw [show (1:ZMod 2).val = 1 by decide,pow_one]

@[simp] theorem extraspecialBlockQuotient_element (a : ExtraspecialBlock.Q) (w : ZMod 2) :
    (ExtraspecialBlock.finQuotient (ExtraspecialBlock.relabel (ExtraspecialBlock.element a w))).toAdd =
      ExtraspecialBlock.vector a := by
  change (ExtraspecialBlock.quotient (ExtraspecialBlock.relabel.symm
    (ExtraspecialBlock.relabel (ExtraspecialBlock.element a w)))).toAdd = _
  rw [ExtraspecialBlock.relabel.symm_apply_apply,ExtraspecialBlock.quotient_element]
  rfl

theorem extraspecialBlockFlip_mem_ker : extraspecialBlockFlip ∈ ExtraspecialBlock.finQuotient.ker := by
  apply MonoidHom.mem_ker.mpr
  apply Multiplicative.toAdd.injective
  rw [extraspecialBlockFlip,extraspecialBlockQuotient_element]
  funext i
  fin_cases i <;> rfl

theorem extraspecialBlockFlip_ne_one : extraspecialBlockFlip ≠ 1 := by
  intro h
  have h' : ExtraspecialBlock.element 0 1 = 1 :=
    ExtraspecialBlock.relabel.injective (h.trans (map_one ExtraspecialBlock.relabel).symm)
  exact ExtraspecialBlock.flip_ne_one (congrArg Subtype.val h')

theorem extraspecialBlockQuotient_ker_central :
    ExtraspecialBlock.finQuotient.ker ≤ Subgroup.center ExtraspecialBlock.finBlock := by
  intro x hx
  have hc : ExtraspecialBlock.relabel.symm x ∈ ExtraspecialBlock.quotient.ker := hx
  rw [ExtraspecialBlock.quotient_ker_eq_center,Subgroup.mem_center_iff] at hc
  rw [Subgroup.mem_center_iff]
  intro y
  apply ExtraspecialBlock.relabel.symm.injective
  simpa only [map_mul] using hc (ExtraspecialBlock.relabel.symm y)

/-- The square of the original extraspecial action is the flip raised to its
quadratic value on the four original binary coordinates. -/
theorem extraspecialBlock_square (g : ExtraspecialBlock.finBlock) :
    g^2 = extraspecialBlockFlip^(extraspecialBlockQuadratic (ExtraspecialBlock.finQuotient g).toAdd).val := by
  obtain ⟨h,rfl⟩ := ExtraspecialBlock.relabel.surjective g
  obtain ⟨⟨a,w⟩,rfl⟩ := ExtraspecialBlock.coordinates.surjective h
  change ExtraspecialBlock.relabel (ExtraspecialBlock.element a w)^2 =
    extraspecialBlockFlip^(extraspecialBlockQuadratic
      (ExtraspecialBlock.finQuotient (ExtraspecialBlock.relabel (ExtraspecialBlock.element a w))).toAdd).val
  rw [extraspecialBlockQuotient_element,extraspecialBlockQuadratic_apply]
  have hdot : ExtraspecialBlock.dot a.2 a.1 =
      ExtraspecialBlock.vector a 0 * ExtraspecialBlock.vector a 2 +
      ExtraspecialBlock.vector a 1 * ExtraspecialBlock.vector a 3 := by
    change a.2.1*a.1.1+a.2.2*a.1.2 = a.1.1*a.2.1+a.1.2*a.2.2
    ring
  rw [← hdot,extraspecialBlockFlip,← map_pow,← map_pow]
  apply congrArg ExtraspecialBlock.relabel
  have ha : a+a = 0 := ZModModule.add_self a
  have hw : w+w = 0 := ZModModule.add_self w
  rw [pow_two,ExtraspecialBlock.element_mul,ha,hw,zero_add]
  exact extraspecialElement_zero_pow _

theorem extraspecialBlockFlip_sq : extraspecialBlockFlip^2 = 1 := by
  have hq : ExtraspecialBlock.finQuotient extraspecialBlockFlip = 1 :=
    MonoidHom.mem_ker.mp extraspecialBlockFlip_mem_ker
  have hone : (1 : Multiplicative (Fin 4 → ZMod 2)).toAdd = 0 := rfl
  simpa only [hq,hone,map_zero,ZMod.val_zero,pow_zero] using
    extraspecialBlock_square extraspecialBlockFlip

end Erdos1162

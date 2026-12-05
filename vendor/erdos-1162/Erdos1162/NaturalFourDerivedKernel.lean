module

public import Erdos1162.NaturalFourQuotientCount
public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Second derived subgroups and kernels of maps onto S₄

`symmetric_four_secondDerived_eq_pairing_ker` identifies the second derived subgroup of `S₄` with
the Klein kernel of its pairing action, and every epimorphism `f : J → S₄` restricts to a surjection
`symmetricFourSecondDerivedMap` from the second derived subgroup of `J` onto that kernel.
`symmetric_four_ker_eq_of_inter_secondDerived_eq` and
`symmetric_four_ker_eq_of_secondDerivedMap_ker_eq` show that the kernel of such an epimorphism is
determined by its restriction to the second derived subgroup.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

open Equiv
open scoped commutatorElement

namespace Erdos1162

private theorem commutator_mem_firstDerived {G : Type*} [Group G] (a b : G) :
    ⁅a,b⁆ ∈ derivedSeries G 1 := by
  change ⁅a,b⁆ ∈ ⁅(⊤ : Subgroup G),⊤⁆
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

private theorem symmetric_three_even_commutator :
    ∀ a b : Perm (Fin 3), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → ⁅a,b⁆ = 1 := by
  decide

private theorem symmetric_three_secondDerived_eq_bot :
    derivedSeries (Perm (Fin 3)) 2 = ⊥ := by
  have ha : derivedSeries (Perm (Fin 3)) 1 ≤ alternatingGroup (Fin 3) := by
    rw [derivedSeries_one]
    exact alternatingGroup.commutator_perm_le
  change ⁅derivedSeries (Perm (Fin 3)) 1,derivedSeries (Perm (Fin 3)) 1⁆ = ⊥
  rw [eq_bot_iff,Subgroup.commutator_le]
  intro a ha' b hb'
  exact Subgroup.mem_bot.mpr (symmetric_three_even_commutator a b
    (Equiv.Perm.mem_alternatingGroup.mp (ha ha'))
    (Equiv.Perm.mem_alternatingGroup.mp (ha hb')))

private abbrev fourSwap (i j : Fin 4) : Perm (Fin 4) := Equiv.swap i j

private def symmetricFourDerivedCycle : Perm (Fin 4) := ⁅fourSwap 0 1,fourSwap 0 2⁆

private def symmetricFourDerivedDouble : Perm (Fin 4) :=
  ⁅symmetricFourDerivedCycle,⁅fourSwap 0 1,fourSwap 0 3⁆⁆

/-- The second derived subgroup is the literal Klein kernel of the pairing action. -/
theorem symmetric_four_secondDerived_eq_pairing_ker :
    derivedSeries (Perm (Fin 4)) 2 = quartetPairingOnFour.ker := by
  apply le_antisymm
  · intro x hx
    have h := map_derivedSeries_le_derivedSeries quartetPairingOnFour 2
      (Subgroup.mem_map_of_mem quartetPairingOnFour hx)
    rw [symmetric_three_secondDerived_eq_bot] at h
    exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp h)
  · apply quartetPairingOnFour_ker_le_of_ne_bot _ inferInstance
    intro hbot
    have h : symmetricFourDerivedDouble ∈ derivedSeries (Perm (Fin 4)) 2 :=
      Subgroup.commutator_mem_commutator
        (commutator_mem_firstDerived (fourSwap 0 1 : Perm (Fin 4)) (fourSwap 0 2))
        (commutator_mem_firstDerived (fourSwap 0 1 : Perm (Fin 4)) (fourSwap 0 3))
    rw [hbot] at h
    exact (by decide : symmetricFourDerivedDouble ≠ 1) (Subgroup.mem_bot.mp h)

variable {J : Type*} [Group J]

/-- Every epimorphism onto the natural symmetric four-point action takes its
source's second derived subgroup into the actual pairing kernel. -/
def symmetricFourSecondDerivedMap (f : J →* Perm (Fin 4)) (hf : Function.Surjective f) :
    derivedSeries J 2 →* quartetPairingOnFour.ker :=
  (f.comp (derivedSeries J 2).subtype).codRestrict _ (fun x => by
    rw [← symmetric_four_secondDerived_eq_pairing_ker, ← map_derivedSeries_eq hf 2]
    exact Subgroup.mem_map_of_mem f x.property)

@[simp] theorem symmetricFourSecondDerivedMap_apply
    (f : J →* Perm (Fin 4)) (hf : Function.Surjective f) (x : derivedSeries J 2) :
    (symmetricFourSecondDerivedMap f hf x).val = f x.val := rfl

theorem symmetricFourSecondDerivedMap_surjective
    (f : J →* Perm (Fin 4)) (hf : Function.Surjective f) :
    Function.Surjective (symmetricFourSecondDerivedMap f hf) := by
  intro z
  have hz : z.val ∈ (derivedSeries J 2).map f := by
    rw [map_derivedSeries_eq hf 2, symmetric_four_secondDerived_eq_pairing_ker]
    exact z.property
  obtain ⟨x,hx,he⟩ := hz
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

private theorem symmetric_four_derived_commutator_test :
    ∀ x : Perm (Fin 4),
      ⁅⁅x,fourSwap 2 3⁆,symmetricFourDerivedCycle⁆ = 1 →
      ⁅⁅x,fourSwap 1 2 * fourSwap 1 3⁆,symmetricFourDerivedCycle⁆ = 1 → x = 1 := by
  decide

private theorem symmetric_four_ker_le_of_inter_secondDerived_le
    (f g : J →* Perm (Fin 4)) (hg : Function.Surjective g)
    (h : f.ker ⊓ derivedSeries J 2 ≤ g.ker) : f.ker ≤ g.ker := by
  intro x hx
  obtain ⟨a,ha⟩ := hg (fourSwap 0 1)
  obtain ⟨b,hb⟩ := hg (fourSwap 0 2)
  have hcomm (y : J) : ⁅⁅g x,g y⁆,symmetricFourDerivedCycle⁆ = 1 := by
    have h₂ : ⁅⁅x,y⁆,⁅a,b⁆⁆ ∈ derivedSeries J 2 :=
      Subgroup.commutator_mem_commutator (commutator_mem_firstDerived x y)
        (commutator_mem_firstDerived a b)
    have h₁ : ⁅⁅x,y⁆,⁅a,b⁆⁆ ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_commutatorElement,map_commutatorElement,
        MonoidHom.mem_ker.mp hx]
      simp [commutatorElement_def]
    have hz := MonoidHom.mem_ker.mp (h ⟨h₁,h₂⟩)
    rw [map_commutatorElement,map_commutatorElement,map_commutatorElement,ha,hb] at hz
    exact hz
  obtain ⟨u,hu⟩ := hg (fourSwap 2 3)
  obtain ⟨v,hv⟩ := hg (fourSwap 1 2 * fourSwap 1 3)
  exact MonoidHom.mem_ker.mpr (symmetric_four_derived_commutator_test (g x)
    (by simpa only [hu] using hcomm u) (by simpa only [hv] using hcomm v))

/-- The full kernel is determined by its intersection with the common second
derived subgroup of the original source. -/
theorem symmetric_four_ker_eq_of_inter_secondDerived_eq
    (f g : J →* Perm (Fin 4)) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker ⊓ derivedSeries J 2 = g.ker ⊓ derivedSeries J 2) : f.ker = g.ker := by
  exact le_antisymm
    (symmetric_four_ker_le_of_inter_secondDerived_le f g hg (h.le.trans inf_le_left))
    (symmetric_four_ker_le_of_inter_secondDerived_le g f hf (h.ge.trans inf_le_left))

/-- Equal kernels on the restricted pairing maps imply equal full kernels. -/
theorem symmetric_four_ker_eq_of_secondDerivedMap_ker_eq
    (f g : J →* Perm (Fin 4)) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : (symmetricFourSecondDerivedMap f hf).ker = (symmetricFourSecondDerivedMap g hg).ker) :
    f.ker = g.ker := by
  apply symmetric_four_ker_eq_of_inter_secondDerived_eq f g hf hg
  ext x
  change (x ∈ f.ker ∧ x ∈ derivedSeries J 2) ↔ (x ∈ g.ker ∧ x ∈ derivedSeries J 2)
  by_cases hx : x ∈ derivedSeries J 2
  · have mem_iff (p : J →* Perm (Fin 4)) (hp : Function.Surjective p) :
        x ∈ p.ker ↔ (⟨x,hx⟩ : derivedSeries J 2) ∈ (symmetricFourSecondDerivedMap p hp).ker := by
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
      constructor
      · exact fun h' => Subtype.ext h'
      · exact congrArg Subtype.val
    rw [mem_iff f hf,mem_iff g hg,h]
  · simp only [hx,and_false]

/-- info: 'Erdos1162.symmetric_four_ker_eq_of_secondDerivedMap_ker_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symmetric_four_ker_eq_of_secondDerivedMap_ker_eq

end Erdos1162

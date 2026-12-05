module

public import Erdos1162.MixedTernarySigns
public import Erdos1162.NineTripleTranslationKernel

/-!
# Translation kernel in the mixed-sign nine-point case

For a transitive `U ≤ S₉` with a three-point minimal block and mixed ternary signs,
`nine_mixed_translation_minimal` shows that the ternary translation kernel `E` is a minimal normal
subgroup, and `nine_mixed_translation_self_centralizing` that its centralizer lies in `E`.
`nine_translation_exists_ternary_character` gives a nontrivial character `E → ZMod 3` by evaluation
on one block.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

local notation "ρ" => tripleBlockWreath U hB hsize
local notation "L" => MonoidHom.range (tripleBlockComponentMap U hsize)
local notation "σ" => MonoidHom.comp Perm.sign (Subgroup.subtype L)
local notation "E" => nineTripleTranslationKernel U hB hsize
local notation "φ" => tripleBlockSignWreath U hB hsize

private noncomputable abbrev nineTernaryCoordinates :=
  vectorKernelCoordinates ρ σ (quartetTernaryKernelEquiv L (tripleBlockComponent_three_dvd U hB hsize))

private theorem nine_mixed_coordinates_surjective_of_normal (hmix : HasMixedTernarySigns φ)
    (N : Subgroup U) (hN : N.Normal) (hNE : N ≤ E) (hne : N ≠ ⊥) :
    Function.Surjective ((nineTernaryCoordinates U hB hsize).comp (N.subgroupOf E).subtype) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let e := nineTernaryCoordinates U hB hsize
  let d := e.comp (N.subgroupOf E).subtype
  let S₀ : AddSubgroup (blockSystem U B → ZMod 3) := d.range.toAddSubgroup
  let S := AddSubgroup.toZModSubmodule 3 S₀
  have he : Function.Injective e := vectorKernelCoordinates_injective ρ σ _
    (tripleBlockWreath_injective U hB hsize)
  have hs : Nat.card (blockSystem U B) = 3 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  have htrans (i j : blockSystem U B) : ∃ g : U ⧸ E, (φ g).right • i = j := by
    obtain ⟨a,ha⟩ := exists_smul_eq U i j
    exact ⟨QuotientGroup.mk' E a,ha⟩
  have hstable (r : U ⧸ E) (v : blockSystem U B → ZMod 3) (hv : v ∈ S) :
      wreathCoordinateRepresentation φ quartetTernaryRepresentation r v ∈ S := by
    change Multiplicative.ofAdd v ∈ d.range at hv
    obtain ⟨n,hn⟩ := hv
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective E r
    let n' : N.subgroupOf E := ⟨MulAut.conjNormal a n.val,hN.conj_mem n.val.val n.property a⟩
    change Multiplicative.ofAdd (wreathCoordinateRepresentation φ quartetTernaryRepresentation
      (QuotientGroup.mk' E a) v) ∈ d.range
    refine ⟨n',?_⟩
    apply Multiplicative.toAdd.injective
    change (e (MulAut.conjNormal a n.val)).toAdd =
      wreathCoordinateRepresentation φ quartetTernaryRepresentation (QuotientGroup.mk' E a) v
    have hv' : (e n.val).toAdd = v := congrArg Multiplicative.toAdd hn
    rw [← hv']
    exact vectorKernelCoordinates_conj ρ σ _ quartetTernaryRepresentation
      (quartetTernaryKernelEquiv_conj L (tripleBlockComponent_three_dvd U hB hsize)) a n.val
  obtain ⟨a,hane⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  let n : N.subgroupOf E := ⟨⟨a.val,hNE a.property⟩,a.property⟩
  have hnot : (d n).toAdd ≠ 0 := by
    intro h
    have hd : d n = d 1 := by
      apply Multiplicative.toAdd.injective
      rw [map_one]
      exact h
    apply hane
    apply Subtype.ext
    have hd' : e n.val = e (1 : E) := hd
    have hm : n.val = 1 := he hd'
    exact congrArg (fun v : E => v.val) hm
  have htop := mixed_ternary_sign_submodule_eq_top φ hs htrans hmix S hstable
    (d n).toAdd ⟨n,rfl⟩ hnot
  intro v
  have hv : v.toAdd ∈ S := htop.symm ▸ Submodule.mem_top
  exact hv

/-- The actual ternary translation kernel is a minimal normal subgroup in
the mixed-sign case. -/
theorem nine_mixed_translation_minimal (hmix : HasMixedTernarySigns φ)
    (N : Subgroup U) (hN : N.Normal) (hNE : N ≤ E) : N = ⊥ ∨ N = E := by
  by_cases hne : N = ⊥
  · exact Or.inl hne
  right
  apply le_antisymm hNE
  intro a ha
  let e := nineTernaryCoordinates U hB hsize
  obtain ⟨n,hn⟩ := nine_mixed_coordinates_surjective_of_normal U hB hsize hmix N hN hNE hne (e ⟨a,ha⟩)
  have he : Function.Injective e := vectorKernelCoordinates_injective ρ σ _
    (tripleBlockWreath_injective U hB hsize)
  have han : n.val = ⟨a,ha⟩ := he hn
  have hav : n.val.val = a := congrArg Subtype.val han
  simpa only [hav] using (show n.val.val ∈ N from n.property)

/-- Any centralizer of the entire translation kernel has trivial signed
block action and hence lies in that actual kernel. -/
theorem nine_mixed_translation_self_centralizing (hmix : HasMixedTernarySigns φ) :
    Subgroup.centralizer (E : Set U) ≤ E := by
  let e := nineTernaryCoordinates U hB hsize
  have he := nine_mixed_coordinates_surjective_of_normal U hB hsize hmix E inferInstance le_rfl
    (nine_triple_translation_kernel_ne_bot U hB hsize)
  intro a ha
  apply (QuotientGroup.eq_one_iff (N := E) a).mp
  change QuotientGroup.mk' E a = 1
  apply QuotientGroup.kerLift_injective ((WreathProduct.map σ).comp ρ)
  rw [map_one]
  apply ternary_sign_wreath_eq_one_of_coordinate_action
  intro v
  obtain ⟨n,hn⟩ := he (Multiplicative.ofAdd v)
  let c : E := n.val
  have hc : e c = Multiplicative.ofAdd v := hn
  have hconj : MulAut.conjNormal a c = c := by
    apply Subtype.ext
    change a*c.val*a⁻¹ = c.val
    rw [← Subgroup.mem_centralizer_iff.mp ha c.val c.property,mul_inv_cancel_right]
  have hactual := vectorKernelCoordinates_conj ρ σ _ quartetTernaryRepresentation
    (quartetTernaryKernelEquiv_conj L (tripleBlockComponent_three_dvd U hB hsize)) a c
  change (e (MulAut.conjNormal a c)).toAdd =
    wreathCoordinateRepresentation φ quartetTernaryRepresentation (QuotientGroup.mk' E a) (e c).toAdd at hactual
  rw [hconj,hc] at hactual
  exact hactual.symm

/-- Evaluation on one original block gives a nontrivial character of the
actual ternary translation kernel. -/
theorem nine_translation_exists_ternary_character :
    ∃ χ : E →* Multiplicative (ZMod 3), ∃ z : E, χ z ≠ 1 := by
  let e := quartetTernaryKernelEquiv L (tripleBlockComponent_three_dvd U hB hsize)
  let f := WreathProduct.kernelCoordinate ρ σ (blockSystem.baseBlock U B)
  let χ := e.toMonoidHom.comp f
  obtain ⟨z,hz⟩ := nine_triple_translation_coordinate_surjective U hB hsize (blockSystem.baseBlock U B)
    (e.symm (Multiplicative.ofAdd (1 : ZMod 3)))
  refine ⟨χ,z,?_⟩
  change e (f z) ≠ 1
  rw [show f z = _ from hz,e.apply_symm_apply]
  decide

/-- info: 'Erdos1162.nine_mixed_translation_self_centralizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_mixed_translation_self_centralizing

end Erdos1162

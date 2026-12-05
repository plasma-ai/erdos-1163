module

public import Erdos1162.TripleBlockTernaryChart

/-!
# Translation kernel of nine-point triple block actions

For a transitive `U ≤ S₉` with a three-point minimal block, `nineTripleTranslationKernel` consists
of the elements that fix every block setwise and act evenly on each triple.
`nine_triple_translation_coordinate_surjective` shows that the kernel projects onto the even part of
the local component at each block. `nine_triple_translation_kernel_ne_bot` shows that the kernel is
nontrivial.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

/-- The actual subgroup fixing every block and acting by even permutations
on each of the original triples. -/
noncomputable abbrev nineTripleTranslationKernel :=
  ((WreathProduct.map (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype)).comp
    (tripleBlockWreath U hB hsize)).ker

private theorem perm_three_sq_of_fixed : ∀ (g : Perm (Fin 3)) (i : Fin 3), g i = i → g^2 = 1 := by
  decide

private theorem perm_three_fourth_of_sign_one : ∀ g : Perm (Fin 3), Perm.sign g = 1 → g^4 = g := by
  decide

/-- Every local cubic on an original block is realized by an element in the
joint translation kernel. The fourth power of a block-fixing lift retains
its local cubic and removes all top and sign components. -/
theorem nine_triple_translation_coordinate_surjective (i : blockSystem U B) :
    Function.Surjective (WreathProduct.kernelCoordinate (tripleBlockWreath U hB hsize)
      (Perm.sign.comp (tripleBlockComponentMap U hsize).range.subtype) i) := by
  classical
  let ρ := tripleBlockWreath U hB hsize
  let L := (tripleBlockComponentMap U hsize).range
  let σ := Perm.sign.comp L.subtype
  let T := inducedGroup U (blockSystem U B)
  have hs : Nat.card (blockSystem U B) = 3 := by
    have h := hB.card_mul_card_blockSystem
    rw [hsize,Nat.card_fin] at h
    omega
  let e := Finite.equivFinOfCardEq hs
  let f := e.permCongrHom.toMonoidHom.comp T.subtype
  have hf : Function.Injective f := e.permCongrHom.injective.comp Subtype.val_injective
  intro d
  obtain ⟨⟨a,ha⟩,hd⟩ := tripleBlockWreath_fullComponent U hB hsize i d.val
  change (ρ a).right • i = i at ha
  change (ρ a).left i = d.val at hd
  have hfix : f ((ρ a).right) (e i) = e i := by
    change e ((ρ a).right • e.symm (e i)) = e i
    rw [e.symm_apply_apply,ha]
  have htop : (ρ (a*a)).right = 1 := by
    apply hf
    rw [map_mul,SemidirectProduct.mul_right,map_mul,map_one,← pow_two]
    exact perm_three_sq_of_fixed _ _ hfix
  have hmem : (a*a)*(a*a) ∈ nineTripleTranslationKernel U hB hsize := by
    show ρ ((a*a)*(a*a)) ∈ (WreathProduct.map σ).ker
    apply mem_ker_map.mpr
    constructor
    · rw [map_mul,SemidirectProduct.mul_right,htop,mul_one]
    · intro j
      apply MonoidHom.mem_ker.mpr
      rw [map_mul,mul_left_apply,htop,inv_one,one_smul,← pow_two,map_pow,Int.units_sq]
  have hinv : (ρ a).right⁻¹ • i = i := by
    calc
      _ = (ρ a).right⁻¹ • ((ρ a).right • i) := congrArg ((ρ a).right⁻¹ • ·) ha.symm
      _ = i := inv_smul_smul _ _
  have hlocal : (ρ (a*a)).left i = d.val*d.val := by
    rw [map_mul,mul_left_apply,hinv,hd]
  refine ⟨⟨(a*a)*(a*a),hmem⟩,?_⟩
  apply Subtype.ext
  change (ρ ((a*a)*(a*a))).left i = d.val
  rw [map_mul,mul_left_apply,htop,inv_one,one_smul,hlocal]
  apply L.subtype_injective
  simp only [← pow_two,← pow_mul]
  exact perm_three_fourth_of_sign_one _ d.property

/-- The joint translation kernel has a nontrivial cubic coordinate. -/
theorem nine_triple_translation_kernel_ne_bot : nineTripleTranslationKernel U hB hsize ≠ ⊥ := by
  intro hbot
  let L := (tripleBlockComponentMap U hsize).range
  have hc : Nat.card (Perm.sign.comp L.subtype).ker ≤ Nat.card (nineTripleTranslationKernel U hB hsize) :=
    Nat.card_le_card_of_surjective _
      (nine_triple_translation_coordinate_surjective U hB hsize (blockSystem.baseBlock U B))
  rw [hbot,Subgroup.card_bot,quartet_pairing_sign_kernel_card_three L
    (tripleBlockComponent_three_dvd U hB hsize)] at hc
  omega

/-- info: 'Erdos1162.nine_triple_translation_coordinate_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_triple_translation_coordinate_surjective

/-- info: 'Erdos1162.nine_triple_translation_kernel_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_triple_translation_kernel_ne_bot

end Erdos1162

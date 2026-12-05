module

public import Erdos1162.QuartetTranslationDual

/-!
# Full Klein translation coordinates for two quartets

For a primitive permutation group `D` on four points, every nontrivial normal subgroup of `D` has
order divisible by four and contains the kernel of the action of `D` on the three pairings
(`quartet_pairing_kernel_le_nontrivial_normal`). For a transitive `U ≤ S_8` with two minimal blocks
of four points, if the block stabilizer acts nonfaithfully on its block, the translation kernel maps
onto the product of both local Klein factors
(`twoQuartetTranslationCoordinates_surjective_of_noninjective`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

private theorem quartet_normal_dvd_order
    {X : Type} [Finite X] (D : Subgroup (Perm X)) [IsPreprimitive D X]
    (hsize : Nat.card X = 4) (N : Subgroup D) [N.Normal] (hN : N ≠ ⊥) :
    4 ∣ Nat.card N := by
  have hfixed : fixedPoints N X ≠ Set.univ := by
    intro h
    apply hN
    apply le_bot_iff.mp
    intro n hn
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx : x ∈ fixedPoints N X := h.symm ▸ Set.mem_univ x
    exact mem_fixedPoints.mp hx (⟨n,hn⟩ : N)
  let : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  let : Nonempty X := Finite.card_pos_iff.mp (by omega)
  let x : X := Classical.choice inferInstance
  have hd := (stabilizer N x).index_dvd_card
  rwa [index_stabilizer_of_transitive, hsize] at hd

/-- Every nontrivial normal subgroup of a primitive quartet component
contains the kernel of its pairing action. -/
theorem quartet_pairing_kernel_le_nontrivial_normal
    {X : Type} [Finite X] (D : Subgroup (Perm X)) [IsPreprimitive D X]
    (hsize : Nat.card X = 4) (N : Subgroup D) [N.Normal] (hN : N ≠ ⊥) :
    (quartetPairing D hsize).rangeRestrict.ker ≤ N := by
  let φ := (quartetPairing D hsize).rangeRestrict
  let V := φ.ker
  have hV : Nat.card V = 4 := quartet_pairing_kernel_card D hsize
  have hI : N ⊓ V ≠ ⊥ := by
    intro h
    let f := φ.comp N.subtype
    have hk : f.ker = ⊥ := by
      apply le_bot_iff.mp
      intro a ha
      have ha' : a.val ∈ N ⊓ V := ⟨a.property,ha⟩
      rw [h, Subgroup.mem_bot] at ha'
      exact Subgroup.mem_bot.mpr (Subtype.ext ha')
    have hd : Nat.card N ∣ Nat.card (quartetPairing D hsize).range :=
      Subgroup.card_dvd_of_injective f (f.ker_eq_bot_iff.mp hk)
    have hr := (quartetPairing D hsize).range.card_subgroup_dvd_card
    rw [Nat.card_perm,Nat.card_fin] at hr
    exact (by decide : ¬ (4 : ℕ) ∣ 6)
      ((quartet_normal_dvd_order D hsize N hN).trans (hd.trans hr))
  have hd := quartet_normal_dvd_order D hsize (N ⊓ V) hI
  have he : (N ⊓ V : Subgroup D) = V :=
    Subgroup.eq_of_le_of_card_ge inf_le_right
      (hV.symm ▸ Nat.le_of_dvd (Nat.card_pos (α := ↥(N ⊓ V : Subgroup D))) hd)
  change V ≤ N
  rw [← he]
  exact inf_le_left

private theorem eq_of_ne_on_two {I : Type} [Finite I] {i j : I}
    (hcard : Nat.card I = 2) (hji : j ≠ i) (y : I) : y = i ∨ y = j := by
  obtain ⟨a,_,ha⟩ := (Nat.card_eq_two_iff' i).mp hcard
  by_cases h : y = i
  · exact Or.inl h
  · exact Or.inr ((ha y h).trans (ha j hji).symm)

section Literal

variable (U : Subgroup (Perm (Fin 8))) [IsPretransitive U (Fin 8)]
  {x : Fin 8} {B : Set (Fin 8)} (hB : IsMinimalBlock U x B)

local notation "ρ" => hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
local notation "τ" => toInducedGroup U (blockSystem U B)
local notation "I" => blockSystem U B
local notation "D" => inducedGroup (stabilizer U B) B

omit [IsPretransitive U (Fin 8)] in
private theorem toInducedGroup_eq_one_of_smul_eq (hblocks : Nat.card I = 2) (a : U) (i : I)
    (ha : a • i = i) : τ a = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro j
  change a • j = j
  by_cases hj : j = i
  · rw [hj]
    exact ha
  · rcases eq_of_ne_on_two hblocks hj (a • j) with h | h
    · exact (hj (MulAction.injective a (h.trans ha.symm))).elim
    · exact h

private noncomputable def blockKernelCoordinate (i : I) : (τ).ker →* D where
  toFun a := (ρ a.val).left i
  map_one' := by
    change (ρ 1).left i = 1
    rw [map_one]
    rfl
  map_mul' a b := by
    have ha : (ρ a.val).right = 1 := a.property
    change (ρ (a.val*b.val)).left i = (ρ a.val).left i * (ρ b.val).left i
    rw [map_mul,mul_left_apply,ha,inv_one,one_smul]

private theorem blockKernelCoordinate_surjective (hblocks : Nat.card I = 2) (i : I) :
    Function.Surjective (blockKernelCoordinate U hB i) := by
  intro d
  obtain ⟨⟨a,ha⟩,had⟩ :=
    hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding
      (Classical.arbitrary _) i d
  exact ⟨⟨a,toInducedGroup_eq_one_of_smul_eq U hblocks a i ha⟩,had⟩

private theorem blockKernelCoordinate_ker_ne_bot (hblocks : Nat.card I = 2)
    (hfaith : ¬ Function.Injective (MulAction.toPermHom (stabilizer U B) B)) :
    (blockKernelCoordinate U hB (blockSystem.baseBlock U B)).ker ≠ ⊥ := by
  let f := MulAction.toPermHom (stabilizer U B) B
  have hf : f.ker ≠ ⊥ := fun he => hfaith (f.ker_eq_bot_iff.mp he)
  obtain ⟨b,hb⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hf
  let a := b.val
  have ha : f a = 1 := b.property
  have hane : a ≠ 1 := fun h => hb (Subtype.ext h)
  have hfix : a.val • blockSystem.baseBlock U B = blockSystem.baseBlock U B := by
    rw [← mem_stabilizer_iff,blockSystem.stabilizer_baseBlock]
    exact a.property
  let k : (τ).ker := ⟨a.val,toInducedGroup_eq_one_of_smul_eq U hblocks a.val _ hfix⟩
  let K := (blockKernelCoordinate U hB (blockSystem.baseBlock U B)).ker
  have hmem : k ∈ K := by
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    exact (congrArg Subtype.val (hB.canonicalLabelling.imprimitiveEmbedding_left_baseLabel
      (Classical.arbitrary _) hfix)).trans ha
  apply Subgroup.ne_bot_iff_exists_ne_one.mpr
  exact ⟨⟨k,hmem⟩,fun h => hane (Subtype.ext (congrArg (fun z : K => z.val.val) h))⟩

/-- If the block-preserving kernel of a two-quartet action has a
nontrivial kernel on its base quartet, both local Klein factors occur
independently in the actual translation kernel. -/
theorem twoQuartetTranslationCoordinates_surjective_of_noninjective
    (hsize : Nat.card B = 4) (hblocks : Nat.card I = 2)
    (hfaith : ¬ Function.Injective (MulAction.toPermHom (stabilizer U B) B)) :
    Function.Surjective (quartetTranslationCoordinates U hB hsize) := by
  classical
  let : IsPreprimitive D B := hB.isPreprimitive_inducedGroup
  let φ := (quartetPairing D hsize).rangeRestrict
  let ψ := quartetPairingKernelBinaryEquiv D hsize
  let E := quartetTranslationKernel U hB hsize
  let i := blockSystem.baseBlock U B
  obtain ⟨j,hji,_⟩ := (Nat.card_eq_two_iff' i).mp hblocks
  have hcases := eq_of_ne_on_two hblocks hji
  let ci := blockKernelCoordinate U hB i
  let cj := blockKernelCoordinate U hB j
  let H := ci.ker.map cj
  let : H.Normal := Subgroup.Normal.map inferInstance cj
    (blockKernelCoordinate_surjective U hB hblocks j)
  have hH : H ≠ ⊥ := by
    intro h
    apply blockKernelCoordinate_ker_ne_bot U hB hblocks hfaith
    apply le_bot_iff.mp
    intro a ha
    have haj : cj a = 1 := Subgroup.mem_bot.mp
      (h ▸ (show cj a ∈ H from ⟨a,ha,rfl⟩))
    have hai : ci a = 1 := ha
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply hB.canonicalLabelling.imprimitiveEmbedding_injective (Classical.arbitrary _)
    apply SemidirectProduct.ext
    · funext y
      rw [Subgroup.coe_one,map_one]
      rcases hcases y with rfl | rfl
      · exact hai
      · exact haj
    · rw [Subgroup.coe_one,map_one]
      exact a.property
  have hK : φ.ker ≤ H := quartet_pairing_kernel_le_nontrivial_normal D hsize H hH
  have hj (z : φ.ker) : ∃ a : E, (ρ a.val).left i = 1 ∧ (ρ a.val).left j = z.val := by
    obtain ⟨a,ha,haz⟩ := hK z.property
    have hia : (ρ a.val).left i = 1 := ha
    have hja : (ρ a.val).left j = z.val := haz
    refine ⟨⟨a.val,?_⟩,hia,hja⟩
    apply mem_ker_map_comp.mpr
    refine ⟨a.property,fun y => ?_⟩
    rcases hcases y with rfl | rfl
    · exact MonoidHom.mem_ker.mpr ((congrArg φ hia).trans (map_one φ))
    · exact MonoidHom.mem_ker.mpr ((congrArg φ hja).trans z.property)
  obtain ⟨s,hs⟩ := exists_smul_eq U j i
  have hs' : (ρ s).right • j = i := hs
  have hsi : (ρ s).right⁻¹ • i = j := inv_smul_eq_iff.mpr hs'.symm
  have hsj : (ρ s).right⁻¹ • j = i := by
    rcases hcases ((ρ s).right⁻¹ • j) with h | h
    · exact h
    · exact (hji ((MulAction.injective (ρ s).right⁻¹) (h.trans hsi.symm))).elim
  have hi (z : φ.ker) : ∃ a : E, (ρ a.val).left i = z.val ∧ (ρ a.val).left j = 1 := by
    let c := MulAut.conjNormal (H := φ.ker) ((ρ s).left i)
    obtain ⟨a,hia,hja⟩ := hj (c.symm z)
    let t := MulAut.conjNormal (H := E) s a
    have htop : (ρ a.val).right = 1 := (mem_ker_map_comp.mp a.property).1
    have hconj (y : I) : (ρ t.val).left y =
        (ρ s).left y * (ρ a.val).left ((ρ s).right⁻¹ • y) * ((ρ s).left y)⁻¹ := by
      change (ρ (s*a.val*s⁻¹)).left y = _
      simp only [map_mul,map_inv,mul_left_apply,SemidirectProduct.mul_right,inv_left_apply,htop,
        mul_one,smul_inv_smul]
    refine ⟨t,?_ ,?_⟩
    · rw [hconj,hsi,hja]
      exact congrArg Subtype.val (c.apply_symm_apply z)
    · rw [hconj,hsj,hia,mul_one,mul_inv_cancel]
  intro v
  obtain ⟨a,ha,ha'⟩ := hi (ψ.symm (Multiplicative.ofAdd (v.toAdd i)))
  obtain ⟨b,hb,hb'⟩ := hj (ψ.symm (Multiplicative.ofAdd (v.toAdd j)))
  let c (y : I) : E →* φ.ker := WreathProduct.kernelCoordinate ρ φ y
  have hea : c i a = ψ.symm (Multiplicative.ofAdd (v.toAdd i)) := Subtype.ext ha
  have hea' : c j a = 1 := Subtype.ext ha'
  have heb : c i b = 1 := Subtype.ext hb
  have heb' : c j b = ψ.symm (Multiplicative.ofAdd (v.toAdd j)) := Subtype.ext hb'
  refine ⟨a*b,Multiplicative.toAdd.injective (funext fun y => ?_)⟩
  change (ψ (c y (a*b))).toAdd = v.toAdd y
  rcases hcases y with rfl | rfl
  · simp only [map_mul,hea,heb,mul_one,ψ.apply_symm_apply]
    rfl
  · simp only [map_mul,hea',heb',one_mul,ψ.apply_symm_apply]
    rfl

end Literal

/-- info: 'Erdos1162.twoQuartetTranslationCoordinates_surjective_of_noninjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoQuartetTranslationCoordinates_surjective_of_noninjective

end Erdos1162

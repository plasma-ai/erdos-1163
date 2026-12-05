module

public import Erdos1162.BinaryProperNormalSaving
public import Erdos1162.ExtraspecialEightRelativeRank
import Mathlib.Tactic

/-!
# Saturation of rank-five normals over the extraspecial top

Proper normal subgroups of the extraspecial group `finBlock` of order thirty-two need at most three
ambient normal generators, with three possible only at index two. Suppose a 2-group of rank at most
five has a transitive top on eight pair blocks isomorphic to `finBlock`. A proper normal subgroup
needing at least five ambient normal generators needs exactly five, its kernel intersection needs
two, and its top image needs three and has index two (`proper_rank_five_extraspecial_top_profile`),
so the subgroup has index two if it contains the kernel.
-/

public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

namespace ExtraspecialBlock

theorem card_finBlock : Nat.card finBlock = 32 :=
  (Nat.card_congr relabel.toEquiv).symm.trans card_block

theorem isPGroup_finBlock : IsPGroup 2 finBlock :=
  IsPGroup.of_card (n := 5) card_finBlock

theorem not_isMulCommutative_finBlock : ¬ IsMulCommutative finBlock := by
  intro h
  have hz := commutator_finBlock_eq_center.symm.trans ((commutator_eq_bot_iff _).mpr h)
  have hc := congrArg (fun H : Subgroup finBlock => Nat.card H) hz
  rw [card_center_finBlock,Subgroup.card_bot] at hc
  omega

/-- A proper normal subgroup of the extraspecial eight-point group has at most
three ambient normal generators. Rank three requires index two. -/
theorem proper_normalGen_finBlock_profile (N : Subgroup finBlock) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 3 ∧ (3 ≤ normalGenerationNumber N → N.index = 2) := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  by_cases hc : N ≤ Subgroup.center finBlock
  · have hNcard := (Subgroup.card_le_of_le hc).trans_eq card_center_finBlock
    have hrel : D.relIndex N ≤ 2 :=
      (Nat.le_of_dvd (Nat.card_pos (α := N)) (D.relIndex_dvd_card N)).trans hNcard
    have hd := normalGen_le_of_relativeBurnside_relIndex isPGroup_finBlock N (k := 1) hrel
    exact ⟨by omega,by omega⟩
  have hDZ : D ≤ Subgroup.center finBlock := by
    rw [← defectClosure_top_eq_center]
    apply Subgroup.normalClosure_mono
    rintro _ (⟨⟨g,n⟩,rfl⟩ | ⟨n,rfl⟩)
    · exact Or.inl ⟨⟨g,⟨n.val,Subgroup.mem_top _⟩⟩,rfl⟩
    · exact Or.inr ⟨⟨n.val,Subgroup.mem_top _⟩,rfl⟩
  have hC : ⁅(⊤ : Subgroup finBlock), N⁆ ≤ D := by
    apply Subgroup.commutator_le.mpr
    intro g _ n hn
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  have hDne : D ≠ ⊥ := by
    intro he
    rw [he] at hC
    exact hc (Subgroup.commutator_top_left_eq_bot_iff_le_center.mp (bot_unique hC))
  have hDcard : Nat.card D = 2 := by
    have hlo := D.one_lt_card_iff_ne_bot.mpr hDne
    have hhi := (Subgroup.card_le_of_le hDZ).trans_eq card_center_finBlock
    omega
  have hrel := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr hDN,hDcard] at hrel
  have htotal := N.index_mul_card
  rw [card_finBlock] at htotal
  have hlo : 2 ≤ N.index := N.one_lt_index_of_ne_top hN
  have hNcard : Nat.card N ≤ 16 := by
    have h := Nat.mul_le_mul_right (Nat.card N) hlo
    rw [htotal] at h
    omega
  have hr : normalGenerationNumber N ≤ 3 := normalGen_le_of_relativeBurnside_relIndex isPGroup_finBlock N
    (k := 3) (by change D.relIndex N ≤ 8; omega)
  refine ⟨hr,?_⟩
  intro hrank
  by_contra hindex
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k,hk⟩ := (isPGroup_finBlock.to_quotient N).exists_card_eq
  change N.index = 2^k at hk
  have hk2 : 2 ≤ k := by
    by_contra! hn
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with h | h
    · have he : N.index = 1 := by simpa only [h,pow_zero] using hk
      omega
    · exact hindex (by simpa only [h,pow_one] using hk)
  have hidx4 : 4 ≤ N.index := by
    rw [hk]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  have hNcard8 : Nat.card N ≤ 8 := by
    have h := Nat.mul_le_mul_right (Nat.card N) hidx4
    rw [htotal] at h
    omega
  have hr2 := normalGen_le_of_relativeBurnside_relIndex isPGroup_finBlock N (k := 2)
    (by change D.relIndex N ≤ 4; omega)
  omega

end ExtraspecialBlock

namespace CyclicBlockCoordinates

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- The actual extraspecial pair top has a nontrivial square. -/
theorem exists_nontrivial_square_of_extraspecial_top (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock) :
    ¬ ∀ g : U, (F.blockPerm g)^2 = 1 := by
  intro hsq
  let f := F.blockPerm.rangeRestrict
  have htwo (x : ExtraspecialBlock.finBlock) : x^2 = 1 := by
    obtain ⟨u,hu⟩ := (e.surjective.comp F.blockPerm.rangeRestrict_surjective) x
    change e (f u) = x at hu
    have h : (f u)^2 = 1 := Subtype.ext (hsq u)
    rw [← hu,← map_pow,h,map_one]
  exact ExtraspecialBlock.not_isMulCommutative_finBlock (IsMulCommutative.of_comm fun a b =>
    (Commute.of_orderOf_dvd_two (fun x => orderOf_dvd_iff_pow_eq_one.mpr (htwo x)) a b).eq)

variable [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)]

/-- A rank-five proper normal over an extraspecial pair top in a group of rank at most
five saturates both rank contributions. Its actual top image has index two. -/
theorem proper_rank_five_extraspecial_top_profile
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    normalGenerationNumber N = 5 ∧ normalGenerationNumber (N ⊓ F.blockKernel) = 2 ∧
      normalGenerationNumber (N.map F.blockPerm.rangeRestrict) = 3 ∧ (N.map F.blockPerm.rangeRestrict).index = 2 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hproper : N.map f ≠ ⊤ := by
    intro hfull
    let : Group.IsNilpotent U := hU.isNilpotent
    have h := F.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hN
    rw [normalGenerationNumber_top_eq_rank] at h
    omega
  let Y := (N.map f).map e.toMonoidHom
  let : Y.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hY : Y ≠ ⊤ := by
    intro ht
    exact hproper (Subgroup.map_injective e.injective
      (ht.trans (Subgroup.map_top_of_surjective _ e.surjective).symm))
  have hy := ExtraspecialBlock.proper_normalGen_finBlock_profile Y hY
  change normalGenerationNumber ((N.map f).map e.toMonoidHom) ≤ 3 ∧
    (3 ≤ normalGenerationNumber ((N.map f).map e.toMonoidHom) →
      ((N.map f).map e.toMonoidHom).index = 2) at hy
  have hi : ((N.map f).map e.toMonoidHom).index = (N.map f).index :=
    Subgroup.index_map_equiv (N.map f) e
  have hn : normalGenerationNumber ((N.map f).map e.toMonoidHom) = normalGenerationNumber (N.map f) :=
    normalGenerationNumber_map_equiv e (N.map f)
  rw [hn,hi] at hy
  have hker : normalGenerationNumber (N ⊓ F.blockKernel) ≤ 2 := by
    have h := F.normalGenerationNumber_le_card_div_four (N := N ⊓ F.blockKernel) hU inferInstance
      (F.exists_nontrivial_square_of_extraspecial_top e) inf_le_right
    simpa only [Nat.card_fin] using h
  have h := normalGenerationNumber_le_add_of_le f hf N le_rfl le_rfl
  rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _] at h
  change normalGenerationNumber N = 5 ∧ normalGenerationNumber (N ⊓ F.blockKernel) = 2 ∧
    normalGenerationNumber (N.map f) = 3 ∧ (N.map f).index = 2
  exact ⟨by omega,by omega,by omega,hy.2 (by omega)⟩

/-- If the saturated normal contains the actual pair kernel, its ambient index is two. -/
theorem proper_rank_five_index_two_of_extraspecial_top_of_kernel_le
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) (hker : F.blockKernel ≤ N) : N.index = 2 := by
  have h := (F.proper_rank_five_extraspecial_top_profile hU e hrank N hN hfive).2.2.2
  rw [N.index_map_eq F.blockPerm.rangeRestrict_surjective
    (by simpa only [MonoidHom.ker_rangeRestrict] using hker)] at h
  exact h

/-- info: 'Erdos1162.CyclicBlockCoordinates.proper_rank_five_index_two_of_extraspecial_top_of_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proper_rank_five_index_two_of_extraspecial_top_of_kernel_le

end CyclicBlockCoordinates

end Erdos1162

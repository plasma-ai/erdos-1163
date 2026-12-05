module

public import Erdos1162.BinaryExtraspecialAbelianizationSaturation
public import Erdos1162.BinaryKernelAugmentation
import Erdos1162.DegreeEightOrdinaryRank

/-!
# Order profile of rank-six extraspecial pair frames

The relative Burnside denominator of the pair kernel lies in the derived subgroup
(`relativeBurnsideDenominator_ker_le_commutator`). For a 2-group of rank at least six whose
eight-block top is the extraspecial block, `extraspecial_rank_six_card_profile` shows that the block
kernel has normal generation number two, `|U| = 128 · |aug|` and `|U'| = 2 · |aug|`, where `aug` is
the augmentation of the kernel normal space.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

private theorem pow_rank_le_abelianization_card {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : 2 ^ Group.rank G ≤ Nat.card (Abelianization G) := by
  let D := relativeBurnsideDenominator (⊤ : Subgroup G)
  have hle : commutator G ≤ D := by
    rw [commutator_def]
    exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
  let : Group.IsNilpotent G := hG.isNilpotent
  have hD : D.index = 2 ^ Group.rank G := by
    rw [← Subgroup.relIndex_top_right,relativeBurnside_relIndex_eq_pow_normalGen hG,
      normalGenerationNumber_top_eq_rank]
  have hdvd := Subgroup.index_dvd_of_le hle
  change D.index ∣ Nat.card (Abelianization G) at hdvd
  rw [hD] at hdvd
  exact Nat.le_of_dvd (Nat.card_pos (α := G ⧸ commutator G)) hdvd

namespace CyclicBlockCoordinates

/-- The relative denominator of the binary pair kernel lies in the ambient derived group. -/
theorem relativeBurnsideDenominator_ker_le_commutator
    {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I) :
    relativeBurnsideDenominator F.blockKernel ≤ commutator U := by
  apply Subgroup.normalClosure_le_normal
  rintro g (⟨⟨u,k⟩,rfl⟩ | ⟨k,rfl⟩)
  · exact Subgroup.commutator_mem_commutator
      (Subgroup.mem_top u) (Subgroup.mem_top (k : U))
  · have h : (k : U)^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one k)
    change (k : U)^2 ∈ commutator U
    rw [h]
    exact (commutator U).one_mem

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- An extraspecial top and rank at least six force the exact kernel, source,
and derived card profile of the binary pair frame. -/
theorem extraspecial_rank_six_card_profile
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : 6 ≤ Group.rank U) :
    normalGenerationNumber F.blockKernel = 2 ∧
      Nat.card U = 128 * Nat.card
        (binaryAugmentation ExtraspecialBlock.finBlock (F.normalSpace F.blockKernel le_rfl)) ∧
      Nat.card (commutator U) = 2 * Nat.card
        (binaryAugmentation ExtraspecialBlock.finBlock (F.normalSpace F.blockKernel le_rfl)) := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let R := binaryAugmentation ExtraspecialBlock.finBlock (F.normalSpace K le_rfl)
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  let : IsPretransitive F.blockPerm.range (Fin 8) := by
    rw [htop]
    exact ⟨ExtraspecialBlock.finBlock_transitive⟩
  have hkerUpper : normalGenerationNumber K ≤ 2 := by
    simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four (N := K) hU
      inferInstance (F.exists_nontrivial_square_of_extraspecial_top e) le_rfl
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hfker : f.ker = K := MonoidHom.ker_rangeRestrict F.blockPerm
  have hsq (k : f.ker) : k^2 = 1 := by
    have hk : k.val ∈ K := hfker ▸ k.property
    let x : K := ⟨k.val,hk⟩
    apply Subtype.ext
    exact congrArg (fun y : K => y.val) (F.bits_square_eq_one x)
  have htopAb : Nat.card (Abelianization F.blockPerm.range) = 16 :=
    (Nat.card_congr e.abelianizationCongr.toEquiv).trans ExtraspecialBlock.card_abelianization_finBlock
  have hUpper := card_abelianization_le_of_binary_elementary_kernel f hf hsq
  rw [hfker,htopAb] at hUpper
  have hLower : 64 ≤ Nat.card (Abelianization U) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hrank).trans (pow_rank_le_abelianization_card hU)
  have hkerRank : normalGenerationNumber K = 2 := by
    by_contra! h
    have hpow : 2 ^ normalGenerationNumber K ≤ 2^1 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hAb : Nat.card (Abelianization U) = 64 := by
    rw [hkerRank] at hUpper
    omega
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hcardR : Nat.card R = Nat.card D := by
    have he : F.normalSpace D hDK = R := by
      change F.normalSpace D hDK =
        binaryAugmentation ExtraspecialBlock.finBlock (F.normalSpace K le_rfl)
      rw [← htop]
      exact F.normalSpace_relativeDenominator_eq_augmentation K le_rfl
    rw [← he,F.card_normalSpace_eq]
  have hcardK : Nat.card K = 4 * Nat.card R := by
    have hc := D.relIndex_mul_card (K := K)
    rw [inf_eq_left.mpr hDK] at hc
    change (relativeBurnsideDenominator K).relIndex K * Nat.card D = Nat.card K at hc
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hkerRank,← hcardR] at hc
    exact hc.symm
  have htopCard := (Nat.card_congr e.toEquiv).trans ExtraspecialBlock.card_finBlock
  have hsource : Nat.card U = 128 * Nat.card R := by
    have hc := Subgroup.card_ker_mul_card_of_surjective hf
    rw [hfker,htopCard,hcardK] at hc
    omega
  have hderived : Nat.card (commutator U) = 2 * Nat.card R := by
    have hc := (commutator U).index_mul_card
    change Nat.card (Abelianization U) * Nat.card (commutator U) = Nat.card U at hc
    rw [hAb,hsource] at hc
    omega
  exact ⟨hkerRank,hsource,hderived⟩

/-- info: 'Erdos1162.CyclicBlockCoordinates.extraspecial_rank_six_card_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extraspecial_rank_six_card_profile

end CyclicBlockCoordinates

end Erdos1162

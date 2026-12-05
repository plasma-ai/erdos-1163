module

public import Erdos1162.BinaryHighTopKernelData
public import Erdos1162.BinaryDegreeSixteenRankSixTop

/-!
# Kernel profile of rank-five actions with a large pair top

For a 2-group of rank at least five with pair coordinates on eight blocks whose top is transitive of
order more than `32`, the pair kernel has exactly two ambient normal generators
(`high_top_normalGen_kernel`). When the top also contains `finBlock` and is one of four checked
large rows, the kernel normal space and its augmentation match the masks of a checked
`RankFivePair`, with the kernel space four times the augmentation
(`large_top_rank_five_kernel_profile`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction TreeSylowEight BinaryPermutationGeneration ExtraspecialBinaryModule BinaryHighTop

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

/-- A rank-five pair action with a large top has exactly two ambient kernel generators. -/
theorem high_top_normalGen_kernel (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U)
    (hlarge : 32 < Nat.card F.blockPerm.range) : normalGenerationNumber F.blockKernel = 2 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have htopP := hU.of_surjective f hf
  have hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1 := by
    intro hs
    have h := F.card_top_eq_eight_of_elementary hs
    omega
  have hKupper :=
    F.normalGenerationNumber_le_card_div_four hU inferInstance hsq (N := F.blockKernel) le_rfl
  rw [Nat.card_fin] at hKupper
  have hTupper : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ 3 := by
    apply (degreeEight_normalGen_le_three_or_conj_finBlock F.blockPerm.range htopP ⊤).resolve_right
    rintro ⟨_,e,he⟩
    let eq := ((MulAut.conj e).subgroupMap F.blockPerm.range).trans (MulEquiv.subgroupCongr he)
    exact (Nat.not_lt_of_ge ((Nat.card_congr eq.toEquiv).trans ExtraspecialBlock.card_finBlock).le) hlarge
  let : Group.IsNilpotent U := hU.isNilpotent
  have h := normalGenerationNumber_le_add_of_le f hf (⊤ : Subgroup U) (b := 3) le_rfl
    (by rw [Subgroup.map_top_of_surjective f hf]; exact hTupper)
  rw [normalGenerationNumber_top_eq_rank,top_inf_eq,
    show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _] at h
  omega

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem extraspecial_submodule_stable_of_top (hE : ExtraspecialBlock.finBlock ≤ F.blockPerm.range)
    {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)} (hM : Stable F.blockPerm.range M) :
    Stable ExtraspecialBlock.finBlock M := by
  intro g v hv
  exact hM ⟨g.val,hE g.property⟩ v hv

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem augmentation_finBlock_le (hE : ExtraspecialBlock.finBlock ≤ F.blockPerm.range)
    (K : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    binaryAugmentation ExtraspecialBlock.finBlock K ≤ binaryAugmentation F.blockPerm.range K := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,v⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨⟨g.val,hE g.property⟩,v⟩,rfl⟩

omit [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem highTop_card_kernel_eq_four_mul_augmentation (hU : IsPGroup 2 U)
    (hK : normalGenerationNumber F.blockKernel = 2) :
    Nat.card (F.normalSpace F.blockKernel le_rfl) =
      4 * Nat.card (binaryAugmentation F.blockPerm.range (F.normalSpace F.blockKernel le_rfl)) := by
  let D := relativeBurnsideDenominator F.blockKernel
  have hDK : D ≤ F.blockKernel := relativeBurnsideDenominator_le _
  rw [← F.normalSpace_relativeDenominator_eq_augmentation F.blockKernel le_rfl,
    F.card_normalSpace_eq,F.card_normalSpace_eq]
  have hc := D.relIndex_mul_card (K := F.blockKernel)
  rw [inf_eq_left.mpr hDK] at hc
  change (relativeBurnsideDenominator F.blockKernel).relIndex F.blockKernel * Nat.card D =
    Nat.card F.blockKernel at hc
  rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hK] at hc
  exact hc.symm

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem top_word_actWord_eq (g : F.blockPerm.range) (w : Fin 128)
    (hg : g.val = elementPermutation ⟨w⟩) (a : BitVec 8) :
    vector (actWord w a) = shift g⁻¹ (vector a) := by
  funext i
  rw [vector_actWord,shift_apply,inv_inv]
  change vector a (action (word w) i) = vector a (g.val i)
  rw [hg,elementPermutation_apply,action_word_eq_bitAction]

/-- The actual large pair top and its actual saturated kernel match one of the
three checked pairs. The augmentation is the same as for its extraspecial subgroup. -/
theorem large_top_rank_five_kernel_profile
    (hU : IsPGroup 2 U) (hrank : 5 ≤ Group.rank U) (hlarge : 32 < Nat.card F.blockPerm.range)
    (H : Subgroup Element) (m : Mask) (hH : F.blockPerm.range = H.map elementPermutation)
    (hm : IndexTwoCensus.members H = maskRow m)
    (hrow : m ∈ [259512229402444357352478392854987422915,
      260215927645423530883757052741940396995,338953159128644469015403805423079260415,
      340282366920938463463374607431768211455])
    (hE : ExtraspecialBlock.finBlock ≤ F.blockPerm.range) :
    let K := F.normalSpace F.blockKernel le_rfl
    let R := binaryAugmentation F.blockPerm.range K
    ∃ k : Fin 15, RankFivePair m k ∧ Nat.card K = 4 * Nat.card R ∧
      (∀ v : BitVec 8, vector v ∈ K ↔ inMask (moduleMask k) v = true) ∧
      (∀ v : BitVec 8, vector v ∈ R ↔ inMask (augmentationMask k) v = true) := by
  let K := F.normalSpace F.blockKernel le_rfl
  let R := binaryAugmentation F.blockPerm.range K
  let R₀ := binaryAugmentation ExtraspecialBlock.finBlock K
  have hK := F.high_top_normalGen_kernel hU hrank hlarge
  have hcard : Nat.card K = 4 * Nat.card R := F.highTop_card_kernel_eq_four_mul_augmentation hU hK
  have hstable : Stable F.blockPerm.range K := F.normalSpace_stable _ _
  obtain ⟨k,hk⟩ := exists_moduleMask K (F.extraspecial_submodule_stable_of_top hE hstable)
  have hsR₀ (v : BitVec 8) : vector v ∈ R₀ ↔ inMask (augmentationMask k) v = true := by
    rw [show R₀ = binaryAugmentation ExtraspecialBlock.finBlock K from rfl,
      augmentation_eq_submoduleOfCodes K k hk,mem_submoduleOfCodes,augmentationMask,inMask_span]
  have hKcard : Nat.card K = axisCodeCount k := card_of_codedSpan _ _ (axis_codedSpan_nodup k).1
    (fun v => (hk v).trans (inMask_span _ _))
  have hR₀card : Nat.card R₀ = axisAugmentationCount k := card_of_codedSpan _ _ (axis_codedSpan_nodup k).2
    (fun v => (hsR₀ v).trans (inMask_span _ _))
  have hle : R₀ ≤ R := F.augmentation_finBlock_le hE K
  have hcardle := Nat.card_le_card_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hkd := extraspecial_head_le_two_check k
  have hecard : Nat.card R ≤ Nat.card R₀ := by omega
  have hRe : R₀ = R := SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le
    (Set.toFinite (R : Set (Fin 8 → ZMod 2))) hle hecard)
  have hR (v : BitVec 8) : vector v ∈ R ↔ inMask (augmentationMask k) v = true := hRe ▸ hsR₀ v
  have hsize : axisCodeCount k = 4 * axisAugmentationCount k := by omega
  have htest : kernelRowTest m k = true := by
    apply List.all_eq_true.mpr
    intro w hw
    have hHg : (⟨w⟩ : Element) ∈ H := by
      apply IndexTwoCensus.mem_members.mp
      rw [hm]
      exact mem_maskRow.mpr (List.mem_filter.mp hw).2
    let g : F.blockPerm.range := ⟨elementPermutation ⟨w⟩,hH.symm ▸ ⟨⟨w⟩,hHg,rfl⟩⟩
    apply List.all_eq_true.mpr
    intro a ha
    have haK : vector a ∈ K := (hk a).mpr
      ((inMask_span _ _).mpr (basis_mem_codedSpan ha))
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply (hk _).mp
      rw [F.top_word_actWord_eq g w rfl]
      exact hstable g⁻¹ _ haK
    · apply (hR _).mp
      rw [vector_xor,F.top_word_actWord_eq g w rfl]
      exact Submodule.subset_span ⟨⟨g⁻¹,⟨vector a,haK⟩⟩,rfl⟩
  exact ⟨k,rankFivePairCheck m hrow k hsize htest,hcard,hk,hR⟩

/-- info: 'Erdos1162.CyclicBlockCoordinates.large_top_rank_five_kernel_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms large_top_rank_five_kernel_profile

end Erdos1162.CyclicBlockCoordinates

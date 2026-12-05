module

public import Erdos1162.BinaryExtraspecialDerivedKernel
public import Erdos1162.BinaryExtraspecialCarryLifts
public import Erdos1162.BinaryExtraspecialCarryCertificate
public import Erdos1162.BinaryExtraspecialCarryGeneration

/-!
# Rank at least six over the extraspecial top

For a 2-group `U` with pair coordinates on eight blocks and top range `finBlock`, a proper normal
subgroup `N` with `5 ≤ normalGenerationNumber N` forces every element of the abelianization to
square to one when `Group.rank U ≤ 5`
(`abelianization_pow_two_of_extraspecial_top_of_proper_rank_five`). From this, such a normal
subgroup forces `6 ≤ Group.rank U` (`six_le_rank_of_extraspecial_top_of_proper_rank_five`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialBinaryModule TreeSylowEight BinaryPermutationGeneration

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

/-- The saturated extraspecial top forces square-triviality in the ambient abelianization. -/
theorem abelianization_pow_two_of_extraspecial_top_of_proper_rank_five
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    ∀ a : Abelianization U, a^2 = 1 := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDker : D ≤ K := relativeBurnsideDenominator_le K
  let M := F.normalSpace K le_rfl
  let A := binaryAugmentation ExtraspecialBlock.finBlock M
  have hD : D = K ⊓ commutator U :=
    F.extraspecial_relativeDenominator_ker_eq_inf_commutator hU htop hrank N hN hfive
  have hA : F.normalSpace D hDker = A := by
    change F.normalSpace D hDker = binaryAugmentation ExtraspecialBlock.finBlock M
    rw [← htop]
    exact F.normalSpace_relativeDenominator_eq_augmentation K le_rfl
  have hstable : Stable ExtraspecialBlock.finBlock M := by
    rw [← htop]
    exact F.normalSpace_stable K le_rfl
  have hK := F.proper_rank_five_extraspecial_top_contains_kernel hU htop hrank N hN hfive
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  have hKrank := (F.proper_rank_five_extraspecial_top_profile hU e hrank N hN hfive).2.1
  rw [inf_eq_right.mpr hK] at hKrank
  have hcard : Nat.card M = 4 * Nat.card A := by
    change Nat.card (F.normalSpace K le_rfl) = _
    rw [← hA,F.card_normalSpace_eq,F.card_normalSpace_eq]
    have hc := D.relIndex_mul_card (K := K)
    rw [inf_eq_left.mpr hDker] at hc
    change (relativeBurnsideDenominator K).relIndex K * Nat.card D = Nat.card K at hc
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hKrank] at hc
    exact hc.symm
  obtain ⟨row,hrow,hM,hAug⟩ := exists_headTwoMasks M hstable hcard
  have hgen_mem (i : Fin 4) : action (word (carryGenerator i)) ∈ F.blockPerm.range := by
    rw [htop,← closure_carryGenerator_actions_eq_finBlock]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  choose u hu using hgen_mem
  have hgen : Subgroup.closure (Set.range fun i : Fin 4 => F.blockPerm (u i)) = F.blockPerm.range := by
    rw [show (fun i => F.blockPerm (u i)) = (fun i => action (word (carryGenerator i))) from funext hu,
      closure_carryGenerator_actions_eq_finBlock,htop]
  let x : Fin 4 → Fin 8 → ZMod 2 := fun i => F.displacement (u i)
  have hs (i : Fin 4) : carryMaskMem row.1 (carryOffsets (squareLetters i) x) := by
    apply (carryMaskMem_iff hM).mpr
    rw [← F.bits_carrySquare u hu]
    exact ⟨⟨(u i)^2,F.top_square_mem_ker u hu i⟩,rfl⟩
  have hr (r : Fin 11) : carryMaskMem row.2 (carryOffsets (carryRelator r) x) := by
    apply (carryMaskMem_iff hAug).mpr
    change carryOffsets (carryRelator r) x ∈ A
    rw [← hA,← F.bits_carryRelator u hu]
    let a := evalCarryLetters u (carryRelator r)
    have ha : a ∈ D := by
      rw [hD]
      exact ⟨F.carryRelator_mem_ker u hu r,evalCarryLetters_derived_mem_commutator u (extraspecialRelator r)⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  apply abelianization_sq_eq_one_of_lifts F.blockPerm u hgen F.bits_square_eq_one
  intro i
  have hsq := (carryMaskMem_iff hAug).mp (carry_squares_mem_augmentation_of_constraints row hrow x hs hr i)
  change carryOffsets (squareLetters i) x ∈ A at hsq
  rw [← F.bits_carrySquare u hu,← hA] at hsq
  obtain ⟨d,hd⟩ := hsq
  have he : (⟨d.val,hDker d.property⟩ : F.blockKernel) =
      ⟨(u i)^2,F.top_square_mem_ker u hu i⟩ :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hd)
  have hle : D ≤ commutator U := hD.symm ▸ inf_le_right
  have he' : (d.val : U) = (u i)^2 := congrArg (fun k : F.blockKernel => k.val) he
  rw [← he']
  exact hle d.property

/-- A proper normal subgroup of ambient normal rank at least five over the literal
extraspecial degree-eight top forces ambient ordinary rank at least six. -/
theorem six_le_rank_of_extraspecial_top_of_proper_rank_five
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) :
    6 ≤ Group.rank U := by
  by_contra h
  have hrank : Group.rank U ≤ 5 := by omega
  have hK := F.proper_rank_five_extraspecial_top_contains_kernel hU htop hrank N hN hfive
  have hexp := F.abelianization_pow_two_of_extraspecial_top_of_proper_rank_five hU htop hrank N hN hfive
  exact h (F.six_le_rank_of_extraspecial_top_of_kernel_le_of_abelianization_pow_two
    hU (MulEquiv.subgroupCongr htop) N hN hfive hK hexp)

/-- info: 'Erdos1162.CyclicBlockCoordinates.six_le_rank_of_extraspecial_top_of_proper_rank_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_le_rank_of_extraspecial_top_of_proper_rank_five

end Erdos1162.CyclicBlockCoordinates

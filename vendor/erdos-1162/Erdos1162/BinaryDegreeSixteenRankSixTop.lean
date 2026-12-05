module

public import Erdos1162.SmallDegreeTwoGroupNormalGeneration
import Mathlib.Tactic

/-!
# Rank-six profiles over an eight-block pair frame

Let `U` be a 2-group of rank at least six with a transitive top on eight pair blocks. An elementary
abelian top gives normal generation numbers three for the pair kernel and three for the top
(`regular_top_rank_six_profile`), while a non-elementary top gives two and four respectively and is
conjugate to `ExtraspecialBlock.finBlock` (`nonelementary_top_rank_six_profile`). In both cases the
kernel's relative Burnside denominator is its intersection with the ambient Burnside denominator.
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

omit [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem rank_six_saturates_pair_frame (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U)
    (b d : ℕ) (hsum : b+d = 6) (hker : normalGenerationNumber F.blockKernel ≤ b)
    (htop : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ d) :
    normalGenerationNumber F.blockKernel = b ∧ normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) = d ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator (⊤ : Subgroup U) ⊓ F.blockKernel := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  have hK : (⊤ : Subgroup U) ⊓ f.ker = F.blockKernel := by rw [top_inf_eq,MonoidHom.ker_rangeRestrict]
  have hI : (⊤ : Subgroup U).map f = ⊤ := Subgroup.map_top_of_surjective _ hf
  have hl : b+d ≤ normalGenerationNumber (⊤ : Subgroup U) := by rw [hsum,normalGenerationNumber_top_eq_rank]; exact hrank
  obtain ⟨hb,hd,he,_⟩ := relativeBurnside_saturation_of_intersection_image f hf hU
    (⊤ : Subgroup U) b d hl (hK.symm ▸ hker) (hI.symm ▸ htop)
  rw [hK] at hb he
  rw [hI] at hd
  exact ⟨hb,hd,he⟩

/-- Six generators over an elementary actual top saturate three kernel and
three top generators, and identify the kernel denominator inside the ambient one. -/
theorem regular_top_rank_six_profile (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) :
    normalGenerationNumber F.blockKernel = 3 ∧ normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) = 3 ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator (⊤ : Subgroup U) ⊓ F.blockKernel := by
  have hker := F.normalGen_le_three_of_elementary_eight_top ElementaryEightModule.regular_three_seeds
    hsq F.blockKernel le_rfl
  have htop : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ 3 := by
    apply normalGen_le_of_binary_card_le_pow (hU.of_surjective _ F.blockPerm.rangeRestrict_surjective)
    rw [Subgroup.card_top,F.card_top_eq_eight_of_elementary hsq]
    decide +kernel
  exact F.rank_six_saturates_pair_frame hU hrank 3 3 rfl hker htop

/-- Six generators over a non-elementary top force the actual extraspecial
conjugacy class, two kernel generators, and a saturated kernel denominator. -/
theorem nonelementary_top_rank_six_profile (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U)
    (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1) :
    normalGenerationNumber F.blockKernel = 2 ∧ normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) = 4 ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator (⊤ : Subgroup U) ⊓ F.blockKernel ∧
      ∃ e : Perm (Fin 8), F.blockPerm.range.map (MulAut.conj e).toMonoidHom = ExtraspecialBlock.finBlock := by
  have hTop := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hker : normalGenerationNumber F.blockKernel ≤ 2 := by
    simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four hU inferInstance hsq le_rfl
  have hGt (x y : Fin 8) : ∃ g ∈ F.blockPerm.range, g x = y := by
    obtain ⟨g,hg⟩ := exists_smul_eq F.blockPerm.range x y
    exact ⟨g.val,g.property,hg⟩
  have htop := normalGenerationNumber_le_four_of_degree_eight hTop hGt (⊤ : Subgroup F.blockPerm.range)
  obtain ⟨hb,hd,he⟩ := F.rank_six_saturates_pair_frame hU hrank 2 4 rfl hker htop
  have hE := degreeEight_normalGen_le_three_or_conj_finBlock F.blockPerm.range hTop (⊤ : Subgroup F.blockPerm.range)
  exact ⟨hb,hd,he,(hE.resolve_left (by omega)).2⟩

/-- info: 'Erdos1162.CyclicBlockCoordinates.nonelementary_top_rank_six_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonelementary_top_rank_six_profile

end Erdos1162.CyclicBlockCoordinates

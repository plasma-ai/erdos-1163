module

public import Erdos1162.SmallDegreeTwoGroupNormalGeneration
public import Erdos1162.BinaryDegreeSixtyFourReduction
public import Erdos1162.BinaryRankNineElementaryWidth

/-!
# Reduction of the rank-nine width bound to two top cases

Let `D` be normal in a 2-group `U` with a nonelementary transitive top on sixteen pair blocks. If
`D` needs at least nine ambient normal generators, either its kernel intersection needs four and its
top image needs five, or its kernel intersection needs at least three and its image is the whole
rank-six top (`CyclicBlockCoordinates.normal_rank_nine_nonelementary_top_cases`). Corresponding
seven-generator bounds for invariant subspaces of the point permutation module imply
`BinaryDegreeThirtyTwoNormalWidth 9 7`
(`binary_degreeThirtyTwo_normalWidth_nine_of_nonelementary_top_width`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration

/-- With a nonelementary sixteen-point top, an actual normal subgroup of
normal rank at least nine gives a rank-four kernel intersection or a full
rank-six top and a kernel intersection of normal rank at least three. -/
theorem CyclicBlockCoordinates.normal_rank_nine_nonelementary_top_cases
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hnon : ¬∀ u : U, (F.blockPerm u)^2 = 1)
    (D : Subgroup U) [D.Normal] (hD : 9 ≤ normalGenerationNumber D) :
    (normalGenerationNumber (D ⊓ F.blockKernel) = 4 ∧ normalGenerationNumber (D.map F.blockPerm.rangeRestrict) = 5) ∨
      (3 ≤ normalGenerationNumber (D ⊓ F.blockKernel) ∧ Group.rank F.blockPerm.range = 6 ∧
        D.map F.blockPerm.rangeRestrict = ⊤) := by
  let f := F.blockPerm.rangeRestrict
  let A := D.map f
  let K := D ⊓ F.blockKernel
  have hf : Function.Surjective f := F.blockPerm.rangeRestrict_surjective
  let : A.Normal := Subgroup.Normal.map inferInstance f hf
  have hTop := hU.of_surjective f hf
  have hk : normalGenerationNumber K ≤ 4 := by
    have h := F.normalGenerationNumber_le_card_div_four (N := K) hU inferInstance hnon inf_le_right
    simpa only [h16] using h
  have ha : normalGenerationNumber A ≤ 6 := by
    have h := normalGenerationNumber_le_card_div_four_add_two hTop inferInstance A
    simpa only [h16] using h
  have hsum := normalGenerationNumber_le_inf_ker_add_map f hf D
  rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict F.blockPerm] at hsum
  change normalGenerationNumber D ≤ normalGenerationNumber K + normalGenerationNumber A at hsum
  by_cases h5 : normalGenerationNumber A = 5
  · exact Or.inl ⟨by change normalGenerationNumber K = 4; omega, h5⟩
  have h6 : normalGenerationNumber A = 6 := by omega
  have hfull : A = ⊤ := by
    by_contra hproper
    have h := normalGenerationNumber_le_five_of_card_eq_sixteen hTop inferInstance h16 A hproper
    omega
  let : Group.IsNilpotent F.blockPerm.range := hTop.isNilpotent
  have hK : 3 ≤ normalGenerationNumber K := by omega
  have hRank : Group.rank F.blockPerm.range = 6 := by rwa [hfull, normalGenerationNumber_top_eq_rank] at h6
  exact Or.inr ⟨hK, hRank, hfull⟩

/-- The normal rank-nine width bound reduces directly to two
nonelementary top cases for the actual kernel intersection. -/
theorem binary_degreeThirtyTwo_normalWidth_nine_of_nonelementary_top_width
    (hFour : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card I = 16 → (¬∀ u : U, (F.blockPerm u)^2 = 1) →
      ∀ (K : Subgroup U) [K.Normal], K ≤ F.blockKernel → normalGenerationNumber K = 4 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 7)
    (hSix : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card I = 16 → Group.rank F.blockPerm.range = 6 →
      ∀ (K : Subgroup U) [K.Normal], K ≤ F.blockKernel → 3 ≤ normalGenerationNumber K →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 7) :
    BinaryDegreeThirtyTwoNormalWidth 9 7 := by
  intro X _ U _ hU h32 D _ hD M hM
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hT, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) inferInstance hU (Fin 16) (by simp [h32])
  let : IsPretransitive F.blockPerm.range (Fin 16) := hT
  have h16 := Nat.card_fin 16
  by_cases hel : ∀ u : U, (F.blockPerm u)^2 = 1
  · exact Generated.mono hM (by decide +kernel : 6 ≤ 7)
      (F.generated_le_six_of_normal_rank_nine_elementary_top h16 hel D hD M hM)
  · rcases F.normal_rank_nine_nonelementary_top_cases hU h16 hel D hD with h | h
    · exact hFour F hU h16 hel (D ⊓ F.blockKernel) inf_le_right h.1 M hM
    · exact hSix F hU h16 h.2.1 (D ⊓ F.blockKernel) inf_le_right h.1 M hM

/-- info: 'Erdos1162.binary_degreeThirtyTwo_normalWidth_nine_of_nonelementary_top_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_degreeThirtyTwo_normalWidth_nine_of_nonelementary_top_width

end Erdos1162

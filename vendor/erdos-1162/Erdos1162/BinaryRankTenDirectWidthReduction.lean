module

public import Erdos1162.BinaryRankNineNormalWidthReduction

/-!
# Reduction of the rank-ten width bound to the rank-six top case

The degree-thirty-two bound `BinaryDegreeThirtyTwoNormalWidth 10 6` follows assuming a width-six
bound for 2-groups `U` acting on `X` with a transitive rank-six top on sixteen pair blocks. The
required case has a subgroup normal in `U`, contained in the pair kernel and needing exactly four
ambient normal generators. The assumed bound gives generation of every `U`-stable subspace of
`X → ZMod 2` by translates of at most six vectors
(`binary_degreeThirtyTwo_normalWidth_ten_of_rank_six_top_width`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration

/-- In the rank-ten normal width problem, a nonelementary top must have
rank six and the actual kernel intersection must have normal rank four. -/
theorem binary_degreeThirtyTwo_normalWidth_ten_of_rank_six_top_width
    (hSix : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card I = 16 → Group.rank F.blockPerm.range = 6 →
      ∀ (K : Subgroup U) [K.Normal], K ≤ F.blockKernel → normalGenerationNumber K = 4 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 6) :
    BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  intro X _ U _ hU h32 D _ hD M hM
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hT, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) inferInstance hU (Fin 16) (by simp [h32])
  let : IsPretransitive F.blockPerm.range (Fin 16) := hT
  have h16 := Nat.card_fin 16
  by_cases hel : ∀ u : U, (F.blockPerm u)^2 = 1
  · exact F.generated_le_six_of_normal_rank_nine_elementary_top h16 hel D (by omega) M hM
  · let f := F.blockPerm.rangeRestrict
    let K := D ⊓ F.blockKernel
    have hf := F.blockPerm.rangeRestrict_surjective
    have htop := hU.of_surjective f hf
    let : Group.IsNilpotent F.blockPerm.range := htop.isNilpotent
    have hk : normalGenerationNumber K ≤ 4 := by
      have h := F.normalGenerationNumber_le_card_div_four (N := K) hU hT hel inf_le_right
      simpa only [h16] using h
    have hsum := normalGenerationNumber_le_inf_ker_add_map f hf D
    rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict F.blockPerm] at hsum
    change normalGenerationNumber D ≤ normalGenerationNumber K + normalGenerationNumber (D.map f) at hsum
    rcases F.normal_rank_nine_nonelementary_top_cases hU h16 hel D (by omega) with h | h
    · have hK : normalGenerationNumber K = 4 := h.1
      have hi : normalGenerationNumber (D.map f) = 5 := h.2
      omega
    · have hi : normalGenerationNumber (D.map f) = 6 := by
        rw [h.2.2, normalGenerationNumber_top_eq_rank, h.2.1]
      exact hSix F hU h16 h.2.1 K inf_le_right (by omega) M hM

/-- info: 'Erdos1162.binary_degreeThirtyTwo_normalWidth_ten_of_rank_six_top_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_degreeThirtyTwo_normalWidth_ten_of_rank_six_top_width

end Erdos1162

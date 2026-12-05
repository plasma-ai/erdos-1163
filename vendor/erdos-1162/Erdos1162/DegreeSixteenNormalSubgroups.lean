module

public import Erdos1162.SmallDegreeTwoGroupNormalGeneration
public import Erdos1162.QuotientLogarithmBounds
import Erdos1162.BinaryDegreeSixteenFullImageIndex
import Erdos1162.BinaryDegreeSixteenRankSixTop
import Erdos1162.BinaryExtraspecialProperImage
import Erdos1162.ExtraspecialQuotientBounds
import Erdos1162.RegularDegreeSixteenNormalF
import Mathlib.Tactic

/-!
# Normal subgroups of transitive 2-groups of degree sixteen

The action on the eight pairs of a central involution determines the index of a
proper normal subgroup needing five normal generators. The same block action
controls the commutator and centralizer logarithms of quotients under excess two.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private theorem index_eq_two_of_five_le_normalGenerationNumber_fin
    {U : Subgroup (Perm (Fin 16))} (hU : IsPGroup 2 U) (htrans : IsPretransitive U (Fin 16))
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) :
    N.index = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsPretransitive U (Fin 16) := htrans
  obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by simp) htrans hU (Fin 8) (by simp)
  let : IsPretransitive C.blockPerm.range (Fin 8) := hC
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
  by_cases hfull : P = ⊤
  · exact C.index_two_of_full_image_of_five_le_normalGen hU N hproper hfive hfull
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · exact (C.elementary_top_kernel_le_of_rank_five_proper_image hU hsq N hfull hfive).2.1
  have hbound := C.normalGenerationNumber_le_card_div_four_add_map hU hC (not_forall.mp hsq) N
  change normalGenerationNumber N ≤ Nat.card (Fin 8) / 4 + normalGenerationNumber P at hbound
  rw [Nat.card_fin] at hbound
  have htrans' (i j : Fin 8) : ∃ g ∈ C.blockPerm.range, g i = j := by
    obtain ⟨g, hg⟩ := hC.exists_smul_eq i j
    exact ⟨g.val, g.property, hg⟩
  obtain ⟨p, hp⟩ :=
    (normalGenerationNumber_le_two_or_map_conj_eq_finBlock hB htrans' P hfull).resolve_left
      (by omega)
  have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
    ext q i
    rfl
  have htop : (C.reindex p).blockPerm.range = ExtraspecialBlock.finBlock := by
    rwa [CyclicBlockCoordinates.reindex_range_blockPerm, hconj]
  let : IsPretransitive (C.reindex p).blockPerm.range (Fin 8) :=
    (C.isPretransitive_reindex_iff p).mpr hC
  have hproper' : N.map (C.reindex p).blockPerm.rangeRestrict ≠ ⊤ := by
    intro h
    apply hfull
    apply Subgroup.comap_injective C.blockPerm.rangeRestrict_surjective
    rw [Subgroup.comap_map_eq, Subgroup.comap_top, MonoidHom.ker_rangeRestrict]
    have h' := congrArg (Subgroup.comap (C.reindex p).blockPerm.rangeRestrict) h
    rw [Subgroup.comap_map_eq, Subgroup.comap_top, MonoidHom.ker_rangeRestrict] at h'
    change N ⊔ (C.reindex p).blockKernel = ⊤ at h'
    simpa only [CyclicBlockCoordinates.reindex_blockKernel] using h'
  exact (C.reindex p).proper_rank_five_extraspecial_top_index_two_of_proper_image hU htop N
    hproper' hfive

/-- A proper normal subgroup of a transitive 2-group of degree sixteen has index
two if it needs at least five ambient normal generators. -/
theorem index_eq_two_of_five_le_normalGenerationNumber_of_card_eq_sixteen
    {X : Type*} [Finite X] {U : Subgroup (Perm X)} (hU : IsPGroup 2 U)
    (htrans : IsPretransitive U X) (hX : Nat.card X = 16) (N : Subgroup U) [N.Normal]
    (hproper : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) : N.index = 2 := by
  let e := Finite.equivFinOfCardEq hX
  let φ := numberedGroupEquiv U e
  let M := N.map φ.toMonoidHom
  let : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hMproper : M ≠ ⊤ := by
    intro h
    exact hproper (φ.mapSubgroup.injective (h.trans (Subgroup.map_equiv_top φ).symm))
  rw [← N.index_map_equiv φ]
  exact index_eq_two_of_five_le_normalGenerationNumber_fin (hU.of_equiv φ)
    (isPretransitive_numberedGroup_iff.mpr htrans) M hMproper
    ((normalGenerationNumber_map_equiv φ N).symm ▸ hfive)

/-- Every nonabelian quotient of a transitive 2-group of degree sixteen and
excess two has a normal subgroup with weighted logarithm at most eight for
coefficient five quarters and centralizer logarithm at most four. -/
theorem quotientLogBound_of_hasExcess_two_of_degree_sixteen {U : Subgroup (Perm (Fin 16))}
    (hU : IsPGroup 2 U) (htrans : IsPretransitive U (Fin 16)) (hexcess : HasExcess U 16 2)
    (N : Subgroup U) [N.Normal] (hQ : ¬ IsMulCommutative (U ⧸ N)) :
    HasQuotientLogBound (U ⧸ N) (5 / 4) 8 4 := by
  obtain ⟨W, hW, hgen⟩ := hexcess.1
  let : W.Normal := hW
  have hgen' : normalGenerationNumber W = 6 := by
    norm_num at hgen
    exact_mod_cast hgen
  have hrank : 6 ≤ Group.rank U := by
    by_cases htop : W = ⊤
    · let : Group.IsNilpotent U := hU.isNilpotent
      rw [htop, normalGenerationNumber_top_eq_rank] at hgen'
      exact hgen'.ge
    · exact six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
        hU htrans (Nat.card_fin 16) W htop (by omega)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsPretransitive U (Fin 16) := htrans
  obtain ⟨C, hC, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by simp) htrans hU (Fin 8) (by simp)
  let : IsPretransitive C.blockPerm.range (Fin 8) := hC
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · exact C.regular_rank_six_normalF_packet hU hsq hrank N (fun h => hQ ⟨⟨h⟩⟩)
  obtain ⟨_, _, _, p, hp⟩ := C.nonelementary_top_rank_six_profile hU hrank hsq
  have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
    ext q i
    rfl
  have htop : (C.reindex p).blockPerm.range = ExtraspecialBlock.finBlock := by
    rwa [CyclicBlockCoordinates.reindex_range_blockPerm, hconj]
  exact (C.reindex p).quotientLogBound_of_extraspecial_block_group hU htop hrank N hQ le_rfl

end Erdos1162

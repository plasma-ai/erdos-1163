module

public import Erdos1162.TransitiveTwoGroupNormalGeneration
public import Erdos1162.BinaryDegreeSixteenTopProfiles
public import Erdos1162.BinaryExtraspecialRankSix
public import Erdos1162.BinaryHighExcessProfile
public import Erdos1162.ElementaryDegreeSixteenProperSaving
import Mathlib.Tactic

/-!
# Proper normal subgroups in small transitive 2-groups

If a proper normal subgroup maps onto the block group, it needs fewer normal generators
than the whole group. A proper image satisfies the small-degree bounds. The degree-sixteen
rank bound then determines when a proper normal subgroup can witness excess.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private theorem exists_numbered_proper_normal {X : Type*} [Finite X] {n : ℕ}
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = n) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    ∃ V : Subgroup (Perm (Fin n)), IsPGroup 2 V ∧ IsPretransitive V (Fin n) ∧
      ∃ M : Subgroup V, M.Normal ∧ M ≠ ⊤ ∧
        normalGenerationNumber M = normalGenerationNumber N ∧ Group.rank V = Group.rank U := by
  let e := Finite.equivFinOfCardEq hX
  let φ := numberedGroupEquiv U e
  let M := N.map φ.toMonoidHom
  have hM : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hMproper : M ≠ ⊤ := by
    intro he
    exact hN (φ.mapSubgroup.injective (he.trans (Subgroup.map_equiv_top φ).symm))
  exact ⟨_, hU.of_equiv φ, isPretransitive_numberedGroup_iff.mpr htrans, M, hM, hMproper,
    normalGenerationNumber_map_equiv φ N, (Group.rank_congr φ).symm⟩

private theorem normalGenerationNumber_le_five_of_card_eq_sixteen_numbered {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = 16) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 5 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) htrans hU (Fin 8) (by simp [hX])
  let : IsPretransitive C.blockPerm.range (Fin 8) := hC
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
  by_cases hfull : P = ⊤
  · have hsave := C.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hN
    have htop := normalGenerationNumber_le_card_div_four_add_two hU htrans (⊤ : Subgroup U)
    rw [hX] at htop
    omega
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · have hker : normalGenerationNumber (N ⊓ f.ker) ≤ Nat.choose 3 (3 / 2) := by
      rw [MonoidHom.ker_rangeRestrict]
      exact C.normalGen_le_choose_half_of_le_ker hU 3 (by simp) _ inf_le_right
    have hcard : Nat.card C.blockPerm.range = 2 ^ 3 := by
      rw [C.card_top_range_of_elementary 0 hsq, Nat.card_fin]
      decide +kernel
    have himage := normalGen_proper_le_log_of_card P hfull (by decide +kernel) hcard
    have hbound := normalGenerationNumber_le_add_of_le f C.blockPerm.rangeRestrict_surjective
      N hker himage
    have hc : Nat.choose 3 (3 / 2) = 3 := by decide +kernel
    omega
  · have himage := (degreeEight_normalGen_le_three_or_conj_finBlock _ hB P).resolve_right
      (fun h => hfull h.1)
    have hbound := C.normalGenerationNumber_le_card_div_four_add_map hU hC (not_forall.mp hsq) N
    rw [Nat.card_fin] at hbound
    change normalGenerationNumber N ≤ 8 / 4 + normalGenerationNumber P at hbound
    omega

/-- Every proper normal subgroup of a transitive 2-group of degree sixteen
has at most five ambient normal generators. -/
theorem normalGenerationNumber_le_five_of_card_eq_sixteen {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = 16) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 5 := by
  obtain ⟨V, hV, ht, M, hM, hMproper, hd, _⟩ := exists_numbered_proper_normal hU htrans hX N hN
  let : M.Normal := hM
  rw [← hd]
  exact normalGenerationNumber_le_five_of_card_eq_sixteen_numbered hV ht (Nat.card_fin 16) M hMproper

private theorem normalGenerationNumber_le_nine_of_card_eq_thirtyTwo_numbered {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = 32) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 9 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) htrans hU (Fin 16) (by simp [hX])
  let : IsPretransitive C.blockPerm.range (Fin 16) := hC
  let f := C.blockPerm.rangeRestrict
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance _ C.blockPerm.rangeRestrict_surjective
  by_cases hfull : P = ⊤
  · have hsave := C.normalGenerationNumber_add_one_le_top_of_map_eq_top hU N hfull hN
    have htop := normalGenerationNumber_le_card_div_four_add_two hU htrans (⊤ : Subgroup U)
    rw [hX] at htop
    omega
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · have hker : normalGenerationNumber (N ⊓ f.ker) ≤ Nat.choose 4 (4 / 2) := by
      rw [MonoidHom.ker_rangeRestrict]
      exact C.normalGen_le_choose_half_of_le_ker hU 4 (by simp) _ inf_le_right
    have hcard : Nat.card C.blockPerm.range = 2 ^ 4 := by
      rw [C.card_top_range_of_elementary 0 hsq, Nat.card_fin]
      decide +kernel
    have himage := normalGen_proper_le_log_of_card P hfull (by decide +kernel) hcard
    have hbound := normalGenerationNumber_le_add_of_le f C.blockPerm.rangeRestrict_surjective
      N hker himage
    have hc : Nat.choose 4 (4 / 2) = 6 := by decide +kernel
    omega
  · have himage := normalGenerationNumber_le_five_of_card_eq_sixteen hB hC (by simp) P hfull
    have hbound := C.normalGenerationNumber_le_card_div_four_add_map hU hC (not_forall.mp hsq) N
    rw [Nat.card_fin] at hbound
    change normalGenerationNumber N ≤ 16 / 4 + normalGenerationNumber P at hbound
    omega

/-- Every proper normal subgroup of a transitive 2-group of degree thirty-two
has at most nine ambient normal generators. -/
theorem normalGenerationNumber_le_nine_of_card_eq_thirtyTwo {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPGroup 2 U) (htrans : IsPretransitive U X)
    (hX : Nat.card X = 32) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) :
    normalGenerationNumber N ≤ 9 := by
  obtain ⟨V, hV, ht, M, hM, hMproper, hd, _⟩ := exists_numbered_proper_normal hU htrans hX N hN
  let : M.Normal := hM
  rw [← hd]
  exact normalGenerationNumber_le_nine_of_card_eq_thirtyTwo_numbered hV ht (Nat.card_fin 32) M hMproper

private theorem six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen_numbered
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (hU : IsPGroup 2 U) (htrans : IsPretransitive U X) (hX : Nat.card X = 16)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) :
    6 ≤ Group.rank U := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) htrans hU (Fin 8) (by simp [hX])
  let : IsPretransitive C.blockPerm.range (Fin 8) := hC
  by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
  · exact C.six_le_rank_of_elementary_top_of_proper_rank_five hU hsq N hN hfive
  by_cases he : ∃ p : Perm (Fin 8),
      C.blockPerm.range.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock
  · obtain ⟨p, hp⟩ := he
    have hconj : p.permCongrHom.toMonoidHom = (MulAut.conj p).toMonoidHom := by
      ext q i
      rfl
    have htop : (C.reindex p).blockPerm.range = ExtraspecialBlock.finBlock := by
      rwa [CyclicBlockCoordinates.reindex_range_blockPerm, hconj]
    let : IsPretransitive (C.reindex p).blockPerm.range (Fin 8) :=
      (C.isPretransitive_reindex_iff p).mpr hC
    exact (C.reindex p).six_le_rank_of_extraspecial_top_of_proper_rank_five hU htop N hN hfive
  · by_contra! hrank
    have h := C.proper_normalGen_le_four_of_nonexceptional_top hU hsq he (by omega) N hN
    omega

/-- A transitive 2-group of degree sixteen has rank at least six if one of its proper normal
subgroups needs at least five ambient normal generators. -/
theorem six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
    {X : Type*} [Finite X] {U : Subgroup (Perm X)}
    (hU : IsPGroup 2 U) (htrans : IsPretransitive U X) (hX : Nat.card X = 16)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) :
    6 ≤ Group.rank U := by
  obtain ⟨V, hV, ht, M, hM, hMproper, hd, hr⟩ := exists_numbered_proper_normal hU htrans hX N hN
  let : M.Normal := hM
  rw [← hd] at hfive
  rw [← hr]
  exact six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen_numbered
    hV ht (Nat.card_fin 16) M hMproper hfive

namespace BinaryNormalF

/-- The excess classification holds for transitive 2-groups of degree sixteen. -/
theorem excessClassificationAtDegree_sixteen : ExcessClassificationAtDegree 16 := by
  refine excessProfile_of_proper_saving (q := 4) (Or.inl rfl) (by decide +kernel) ?_ ?_
  · intro U hU htrans N hN
    simpa only [Nat.card_fin] using normalGenerationNumber_le_card_div_four_add_two hU htrans N
  · intro U hU htrans N hN hproper hfive
    exact six_le_rank_of_five_le_normalGenerationNumber_of_card_eq_sixteen
      hU htrans (Nat.card_fin 16) N hproper hfive

end BinaryNormalF

end Erdos1162

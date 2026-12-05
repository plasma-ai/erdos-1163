module

public import Erdos1162.BinaryDegreeSixtyFourReduction
public import Erdos1162.SmallDegreeTwoGroupNormalGeneration
import Mathlib.Tactic

/-!
# Kernel and top saturation at rank ten

In a transitive 2-group of degree `32`, a normal subgroup with at least ten normal generators is the
whole group, of rank ten (`binary_degree_thirty_two_normal_at_rank_ten`). Rank at least ten forces
every sixteen-block pair frame to be elementary with six kernel normal generators and top rank four,
or nonelementary with four and six (`rank_ten_kernel_top_saturation`), so
`BinaryDegreeThirtyTwoNormalWidth 10 6` follows from width six in these two branches
(`binary_degree_thirty_two_width_six_of_frame_branches`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

open BinaryPermutationGeneration

/-- A normal subgroup of ambient normal rank at least ten is the whole
transitive binary group of degree thirty-two. Its ordinary rank is ten. -/
theorem binary_degree_thirty_two_normal_at_rank_ten
    {X : Type} [Finite X] (U : Subgroup (Perm X)) [IsPretransitive U X]
    (hU : IsPGroup 2 U) (h32 : Nat.card X = 32)
    (D : Subgroup U) [D.Normal] (hD : 10 ≤ normalGenerationNumber D) :
    D = ⊤ ∧ Group.rank U = 10 := by
  have hfull : D = ⊤ := by
    by_contra hp
    have h := normalGenerationNumber_le_nine_of_card_eq_thirtyTwo hU inferInstance h32 D hp
    omega
  have hbound := normalGenerationNumber_le_card_div_four_add_two hU inferInstance D
  let : Group.IsNilpotent U := hU.isNilpotent
  rw [hfull, normalGenerationNumber_top_eq_rank] at hD hbound
  exact ⟨hfull, by omega⟩

namespace CyclicBlockCoordinates

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

omit [IsPretransitive F.blockPerm.range I] in
private theorem rank_le_kernel_add_top (hU : IsPGroup 2 U) :
    Group.rank U ≤ normalGenerationNumber F.blockKernel + Group.rank F.blockPerm.range := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  let : Group.IsNilpotent F.blockPerm.range := (hU.of_surjective f hf).isNilpotent
  have h := normalGenerationNumber_le_inf_ker_add_map f hf (⊤ : Subgroup U)
  rw [top_inf_eq, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf,
    MonoidHom.ker_rangeRestrict, normalGenerationNumber_top_eq_rank, normalGenerationNumber_top_eq_rank] at h
  exact h

/-- Rank ten forces equality in the kernel and top bounds of every literal
sixteen-block pair frame. -/
theorem rank_ten_kernel_top_saturation (hU : IsPGroup 2 U) (h16 : Nat.card I = 16)
    (hhigh : 10 ≤ Group.rank U) :
    ((∀ u : U, (F.blockPerm u)^2 = 1) ∧
      normalGenerationNumber F.blockKernel = 6 ∧ Group.rank F.blockPerm.range = 4) ∨
    ((¬ ∀ u : U, (F.blockPerm u)^2 = 1) ∧
      normalGenerationNumber F.blockKernel = 4 ∧ Group.rank F.blockPerm.range = 6) := by
  have hgen := F.rank_le_kernel_add_top hU
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hTop := hU.of_surjective f hf
  let : Group.IsNilpotent F.blockPerm.range := hTop.isNilpotent
  by_cases hel : ∀ u : U, (F.blockPerm u)^2 = 1
  · have hK := F.normalGen_le_choose_half_of_le_ker hU 4 (show Nat.card I = 2^4 from h16)
      F.blockKernel le_rfl
    let : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
    have hcard := (F.card_top_range_of_elementary (Classical.choice inferInstance) hel).trans h16
    have hR := rank_le_natLog_card F.blockPerm.range
    rw [hcard] at hR
    have hlog : Nat.log 2 16 = 4 := by decide +kernel
    rw [hlog] at hR
    have hbinom : (4:ℕ).choose (4/2) = 6 := by decide +kernel
    rw [hbinom] at hK
    exact Or.inl ⟨hel, by omega, by omega⟩
  · have hK := F.normalGenerationNumber_le_card_div_four hU inferInstance hel le_rfl
    have hR := normalGenerationNumber_le_card_div_four_add_two hTop inferInstance (⊤ : Subgroup F.blockPerm.range)
    rw [normalGenerationNumber_top_eq_rank, h16] at hR
    rw [h16] at hK
    exact Or.inr ⟨hel, by omega, by omega⟩

end CyclicBlockCoordinates

/-- The native rank-ten width-six statement follows from the two saturated
literal pair-frame branches. -/
theorem binary_degree_thirty_two_width_six_of_frame_branches
    (hElementary : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      [IsPretransitive U X] (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card X = 32 → Nat.card I = 16 →
      (∀ u : U, (F.blockPerm u)^2 = 1) → normalGenerationNumber F.blockKernel = 6 → Group.rank F.blockPerm.range = 4 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 6)
    (hNonElementary : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      [IsPretransitive U X] (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card X = 32 → Nat.card I = 16 →
      (¬ ∀ u : U, (F.blockPerm u)^2 = 1) → normalGenerationNumber F.blockKernel = 4 → Group.rank F.blockPerm.range = 6 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 6) :
    BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  intro X _ U _ hU h32 D _ hD M hM
  have hr := (binary_degree_thirty_two_normal_at_rank_ten U hU h32 D hD).2
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hT, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) inferInstance hU (Fin 16) (by simp [h32])
  let : IsPretransitive F.blockPerm.range (Fin 16) := hT
  have h16 := Nat.card_fin 16
  rcases F.rank_ten_kernel_top_saturation hU h16 (by omega : 10 ≤ Group.rank U) with
    ⟨hel, hK, hR⟩ | ⟨hnonel, hK, hR⟩
  · exact hElementary F hU h32 h16 hel hK hR M hM
  · exact hNonElementary F hU h32 h16 hnonel hK hR M hM

end Erdos1162

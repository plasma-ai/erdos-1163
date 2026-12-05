module

public import Erdos1162.BinaryCommonInnerFrame
public import Erdos1162.RegularPairConfiguration
public import Erdos1162.ExtraspecialPairConfiguration
public import Erdos1162.BinaryPairFrameSplitAction

/-!
# Parity displacement rows of split rank-ten inner frames

For the regular and extraspecial pair configurations, defines the inner kernels and checks that
every generator displacement and the all-ones word lie in them and that every generator top is
trivial, a common regular translation, or one of two further extraspecial tops. A split inner frame
on eight blocks with these tops and kernels has the common inner rows
(`hasCommonInnerRows_of_zeroLiftTop`) and realizes every parity displacement row
(`regular_parity_rows_of_zeroLiftTop`, `extraspecial_parity_rows_of_zeroLiftTop`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162

open Equiv

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace BinaryRankTenSplitRows.Regular

def innerKernel : Submodule (ZMod 2) BinaryEightRows :=
  (linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ)).range

theorem offset_preimages : ∀ k : Fin 7, ∃ v : Fin 4 → ZMod 2,
    linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) v = RegularPairConfiguration.generatorDisplacement k := by
  decide +kernel

theorem contains_one : linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) 1 = (1 : BinaryEightRows) := by
  decide +kernel

theorem top_cases : ∀ k : Fin 7,
    RegularPairConfiguration.generatorPerm k = 1 ∨ ∃ j : Fin 3, RegularPairConfiguration.generatorPerm k = binaryCommonRegularTranslation j := by
  decide +kernel

end BinaryRankTenSplitRows.Regular

namespace BinaryRankTenSplitRows.Extraspecial

def innerKernel : Submodule (ZMod 2) BinaryEightRows :=
  (linearMapOfCodes 8 (![135,102,30] : Fin 3 → ℕ)).range

theorem offset_preimages : ∀ k : Fin 7, ∃ v : Fin 3 → ZMod 2,
    linearMapOfCodes 8 (![135,102,30] : Fin 3 → ℕ) v = ExtraspecialPairConfiguration.generatorDisplacement k := by
  decide +kernel

theorem contains_one : linearMapOfCodes 8 (![135,102,30] : Fin 3 → ℕ) 1 = (1 : BinaryEightRows) := by
  decide +kernel

theorem top_cases : ∀ k : Fin 7,
    ExtraspecialPairConfiguration.generatorPerm k = 1 ∨ (∃ j : Fin 3, ExtraspecialPairConfiguration.generatorPerm k = binaryCommonRegularTranslation j) ∨
      ExtraspecialPairConfiguration.generatorPerm k = ExtraspecialPairConfiguration.generatorPerm 5 ∨ ExtraspecialPairConfiguration.generatorPerm k = ExtraspecialPairConfiguration.generatorPerm 6 := by
  decide +kernel

end BinaryRankTenSplitRows.Extraspecial

namespace CyclicBlockCoordinates

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

/-- A split inner frame supplies the four common translation rows. -/
theorem hasCommonInnerRows_of_zeroLiftTop (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3, binaryCommonRegularTranslation i ∈ E.blockPerm.range)
    (hone : (1 : BinaryEightRows) ∈ E.normalSpace E.blockKernel le_rfl) : E.HasCommonInnerRows := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact E.exists_with_top_offset_of_zeroLiftTop hzero 1 E.blockPerm.range.one_mem 1 hone
  · exact E.exists_with_top_offset_of_zeroLiftTop hzero _ (hreg j) 0
      ((E.normalSpace E.blockKernel le_rfl).zero_mem)

/-- The split regular frame supplies every actual parity displacement row. -/
theorem regular_parity_rows_of_zeroLiftTop (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3, binaryCommonRegularTranslation i ∈ E.blockPerm.range)
    (hK : BinaryRankTenSplitRows.Regular.innerKernel ≤ E.normalSpace E.blockKernel le_rfl) : E.HasCommonInnerRows ∧
      ∀ k : Fin 7, ∃ t : T, E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ E.displacement t = RegularPairConfiguration.generatorDisplacement k := by
  refine ⟨E.hasCommonInnerRows_of_zeroLiftTop hzero hreg (hK ⟨1,BinaryRankTenSplitRows.Regular.contains_one⟩), ?_⟩
  intro k
  have ht : RegularPairConfiguration.generatorPerm k ∈ E.blockPerm.range := by
    rcases BinaryRankTenSplitRows.Regular.top_cases k with h | ⟨j,h⟩
    · rw [h]
      exact E.blockPerm.range.one_mem
    · rw [h]
      exact hreg j
  exact E.exists_with_top_offset_of_zeroLiftTop hzero _ ht _ (hK (BinaryRankTenSplitRows.Regular.offset_preimages k))

/-- The split extraspecial frame supplies every actual parity displacement row. -/
theorem extraspecial_parity_rows_of_zeroLiftTop (hzero : E.zeroLiftTop = ⊤)
    (hreg : ∀ i : Fin 3, binaryCommonRegularTranslation i ∈ E.blockPerm.range)
    (hfive : ExtraspecialPairConfiguration.generatorPerm 5 ∈ E.blockPerm.range)
    (hsix : ExtraspecialPairConfiguration.generatorPerm 6 ∈ E.blockPerm.range)
    (hK : BinaryRankTenSplitRows.Extraspecial.innerKernel ≤ E.normalSpace E.blockKernel le_rfl) : E.HasCommonInnerRows ∧
      ∀ k : Fin 7, ∃ t : T, E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧ E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k := by
  refine ⟨E.hasCommonInnerRows_of_zeroLiftTop hzero hreg (hK ⟨1,BinaryRankTenSplitRows.Extraspecial.contains_one⟩), ?_⟩
  intro k
  have ht : ExtraspecialPairConfiguration.generatorPerm k ∈ E.blockPerm.range := by
    rcases BinaryRankTenSplitRows.Extraspecial.top_cases k with h | ⟨j,h⟩ | h | h
    · rw [h]
      exact E.blockPerm.range.one_mem
    · rw [h]
      exact hreg j
    · exact h.symm ▸ hfive
    · exact h.symm ▸ hsix
  exact E.exists_with_top_offset_of_zeroLiftTop hzero _ ht _ (hK (BinaryRankTenSplitRows.Extraspecial.offset_preimages k))

end CyclicBlockCoordinates
end Erdos1162

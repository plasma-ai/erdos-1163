module

public import Erdos1162.ExtraspecialEightStructure
public import Erdos1162.RelativeBurnside

/-!
# Relative Burnside defects of the degree-eight extraspecial block

The normal closure of the relative Burnside defects (commutators and squares) of the whole
eight-point block `finBlock` is its center (`defectClosure_top_eq_center`), so this closure has
index sixteen in `finBlock` (`defectClosure_top_relIndex_eq_sixteen`). The proof uses that
`finQuotient` kills every square because its target has exponent two.
-/

public section

open scoped commutatorElement

namespace Erdos1162.ExtraspecialBlock

/-- The quotient map of the eight-point block kills every square, because its
target is an elementary abelian group of exponent two. -/
private theorem finQuotient_sq_eq_one (x : finBlock) : finQuotient (x ^ 2) = 1 := by
  refine Multiplicative.toAdd.injective ?_
  funext k
  rw [map_pow, pow_two, toAdd_mul, toAdd_one, Pi.add_apply, Pi.zero_apply]
  have hbit : ∀ c : Bit, c + c = 0 := by decide
  exact hbit _

/-- Normal closure of the ambient commutators and squares in the eight-point
block is its center. -/
theorem defectClosure_top_eq_center :
    Subgroup.normalClosure (relativeBurnsideDefects (⊤ : Subgroup finBlock)) =
      Subgroup.center finBlock := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ (⟨⟨u, v⟩, rfl⟩ | ⟨v, rfl⟩)
    · rw [← commutator_finBlock_eq_center]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) v.property
    · rw [← finQuotient_ker_eq_center]
      exact finQuotient_sq_eq_one (v : finBlock)
  · rw [← commutator_finBlock_eq_center, commutator_def, Subgroup.commutator_le]
    intro u _ v _
    exact Subgroup.subset_normalClosure (Or.inl ⟨(u, ⟨v, Subgroup.mem_top v⟩), rfl⟩)

/-- The center of the eight-point block has index sixteen, so the relative
denominator of the whole group has that index too. -/
theorem defectClosure_top_relIndex_eq_sixteen :
    (Subgroup.normalClosure (relativeBurnsideDefects (⊤ : Subgroup finBlock))).relIndex ⊤ = 16 := by
  rw [defectClosure_top_eq_center, Subgroup.relIndex_top_right, ← finQuotient_ker_eq_center,
    Subgroup.index_ker, MonoidHom.range_eq_top.mpr finQuotient_surjective, Subgroup.card_top,
    Nat.card_eq_fintype_card]
  decide

end Erdos1162.ExtraspecialBlock

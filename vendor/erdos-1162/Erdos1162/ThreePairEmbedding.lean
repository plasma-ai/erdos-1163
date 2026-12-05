module

public import Erdos1162.MinimalBlock
public import Erdos1162.ThreePairGroup

/-!
# Embedding a group preserving three pairs

Let `U` act transitively on a set `Ω` of six points with a block `B` of two points. By the degree
product its translates are three pairs partitioning `Ω`. Numbering the translates and naming the two
points of `B` by `C₂`, the point bijection of the canonical labelling `(Σ_B, β_B, B)` identifies `Ω`
with the six points `C₂ × Fin 3` so that the translates become the pairs `C₂ × {i}`. Then every
element of `U` acts by a permutation in the group `W` preserving the three pairs, and the
isomorphism `W ≃* S₄ × C₂` gives a homomorphism `U →* S₄ × C₂`, injective when `U` acts
faithfully. This covers a minimal nontrivial block of size two.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1162

variable {U Ω : Type*} [Group U] [MulAction U Ω] [IsPretransitive U Ω] {B : Set Ω}

/-- If `U` acts transitively on six points with a block `B` of two points, a bijection of the points
with `C₂ × Fin 3` carries the translates of `B` to the three pairs `C₂ × {i}`: two points have
images in the same pair exactly when they lie in the same translate. Every element of `U` then acts
by a permutation in the group `W` preserving the three pairs. -/
theorem exists_equiv_forall_mem_pairPartitionStabilizer (hΩ : Nat.card Ω = 6) (hB : IsBlock U B)
    (hB₂ : Nat.card B = 2) :
    ∃ φ : Ω ≃ Multiplicative (ZMod 2) × Fin 3,
      (∀ ω₁ ω₂ : Ω, (φ ω₁).2 = (φ ω₂).2 ↔ blockContaining U B ω₁ = blockContaining U B ω₂) ∧
        ∀ u : U, φ.permCongr (MulAction.toPerm u) ∈ pairPartitionStabilizer := by
  have hne : B.Nonempty := Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (by omega)).1
  have hcard : Nat.card (blockSystem U B) = 3 := by
    have h := card_mul_card_blockSystem hB hne
    rw [hB₂, hΩ] at h
    omega
  have : Finite (blockSystem U B) := Nat.finite_of_card_ne_zero (by omega)
  let S := canonicalLabelling hB hne
  have hS : Nat.card S.baseBlock = 2 := hB₂
  have : Finite S.baseBlock := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g⟩ : Nonempty (Transversal U S.baseLabel) := inferInstance
  let eB : S.baseBlock ≃ Multiplicative (ZMod 2) :=
    (Finite.equivFinOfCardEq hS).trans (Finite.equivFinOfCardEq (by
      rw [Nat.card_eq_fintype_card]
      rfl)).symm
  let eL : blockSystem U B ≃ Fin 3 := Finite.equivFinOfCardEq hcard
  have hpair (ω : Ω) : ((S.pointEquiv g).symm.trans (Equiv.prodCongr eB eL) ω).2 =
      eL (blockContaining U B ω) := by
    change eL ((S.pointEquiv g).symm ω).2 = _
    rw [LabelledBlockSystem.pointEquiv_symm_apply_snd, canonicalLabelling_blockMap_apply]
  refine ⟨(S.pointEquiv g).symm.trans (Equiv.prodCongr eB eL), fun ω₁ ω₂ => ?_, fun u =>
    ⟨eL.permCongr (MulAction.toPerm u), fun x => ?_⟩⟩
  · rw [hpair, hpair, eL.injective.eq_iff]
  · change eL ((S.pointEquiv g).symm (u • S.pointEquiv g ((eB.prodCongr eL).symm x))).2 =
      eL (u • eL.symm x.2)
    rw [LabelledBlockSystem.pointEquiv_symm_apply_snd, map_smul,
      LabelledBlockSystem.blockMap_pointEquiv]
    rfl

/-- If `U` acts faithfully and transitively on six points with a block `B` of two points, so that
the translates of `B` are three pairs partitioning the points, there is an injective homomorphism
`U →* S₄ × C₂`. -/
theorem exists_injective_permFourProd_of_isBlock [FaithfulSMul U Ω] (hΩ : Nat.card Ω = 6)
    (hB : IsBlock U B) (hB₂ : Nat.card B = 2) :
    ∃ ι : U →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2), Function.Injective ι := by
  obtain ⟨φ, -, hφ⟩ := exists_equiv_forall_mem_pairPartitionStabilizer hΩ hB hB₂
  let ρ : U →* Equiv.Perm (Multiplicative (ZMod 2) × Fin 3) :=
    φ.permCongrHom.toMonoidHom.comp (toPermHom U Ω)
  have hρ : Function.Injective ρ := φ.permCongrHom.injective.comp MulAction.toPerm_injective
  refine ⟨pairPartitionStabilizerEquiv.toMonoidHom.comp (ρ.codRestrict _ hφ), ?_⟩
  exact pairPartitionStabilizerEquiv.injective.comp fun u v h => hρ (congrArg Subtype.val h)

/-- If `U` acts faithfully and transitively on six points with a minimal nontrivial block `B` of
two points, there is an injective homomorphism `U →* S₄ × C₂`. -/
theorem IsMinimalBlock.exists_injective_permFourProd [FaithfulSMul U Ω] {ω₀ : Ω}
    (hB : IsMinimalBlock U ω₀ B) (hΩ : Nat.card Ω = 6) (hB₂ : Nat.card B = 2) :
    ∃ ι : U →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2), Function.Injective ι :=
  exists_injective_permFourProd_of_isBlock hΩ hB.isBlock hB₂

end Erdos1162

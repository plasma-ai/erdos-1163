module

public import Erdos1162.ImprimitiveEmbedding

/-!
# Minimal blocks

A minimal nontrivial block through a point `ω₀` is a nontrivial block containing `ω₀` that contains
no smaller nontrivial block through `ω₀`. For a transitive action, a block `B` through `ω₀` is
minimal exactly when its setwise stabilizer `A_B` covers `A_{ω₀}` and is not all of `A`; a finite
transitive action that is not primitive has one through every point. The group `L_B` induced on a
minimal block by its setwise stabilizer is primitive, and the block size `|B|` and the number of
blocks `|Σ_B|` are at least two, multiply to `|Ω|`, and are smaller than `|Ω|`.

A minimal block is used through its canonical labelling `(Σ_B, β_B, B)`, whose base block is `B`,
whose induced groups are `L_B` and the group induced on `Σ_B`, and whose point bijection and
imprimitive embedding are those of the labelled block system.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1162

/-- `B` is a minimal nontrivial block through `ω₀`: a nontrivial block containing `ω₀` such that no
nontrivial block `C` satisfies `ω₀ ∈ C ⊂ B`. -/
structure IsMinimalBlock (A : Type*) {Ω : Type*} [Group A] [MulAction A Ω] (ω₀ : Ω) (B : Set Ω) :
    Prop where
  /-- `B` is a block. -/
  isBlock : IsBlock A B
  /-- `B` is nontrivial: it has two points and is not all of `Ω`. -/
  not_isTrivialBlock : ¬IsTrivialBlock B
  /-- `B` contains `ω₀`. -/
  mem : ω₀ ∈ B
  /-- Every nontrivial block `C` with `ω₀ ∈ C ⊆ B` is `B`. -/
  eq_of_subset : ∀ ⦃C : Set Ω⦄, IsBlock A C → ¬IsTrivialBlock C → ω₀ ∈ C → C ⊆ B → C = B

variable {A Ω : Type*} [Group A] [MulAction A Ω]

section Stabilizer

variable [IsPretransitive A Ω] {ω₀ : Ω} {B : Set Ω}

/-- A block `B` through `ω₀` is a subsingleton exactly when `A_B = A_{ω₀}`. -/
theorem subsingleton_iff_stabilizer_eq (hB : IsBlock A B) (hω₀ : ω₀ ∈ B) :
    B.Subsingleton ↔ stabilizer A B = stabilizer A ω₀ := by
  constructor
  · intro h
    rw [h.eq_singleton_of_mem hω₀, stabilizer_singleton]
  · intro h
    rw [← hB.orbit_stabilizer_eq hω₀, h]
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact a.2.trans a'.2.symm

/-- A block `B` through `ω₀` is all of `Ω` exactly when `A_B = A`. -/
theorem eq_univ_iff_stabilizer_eq_top (hB : IsBlock A B) (hω₀ : ω₀ ∈ B) :
    B = Set.univ ↔ stabilizer A B = ⊤ := by
  constructor
  · rintro rfl
    exact stabilizer_univ_eq_top A Ω
  · intro h
    rw [← hB.orbit_stabilizer_eq hω₀, h]
    refine Set.eq_univ_of_forall fun ω => ?_
    obtain ⟨a, rfl⟩ := exists_smul_eq A ω₀ ω
    exact ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩

/-- For blocks `B` and `C` through `ω₀`, `A_C ≤ A_B` exactly when `C ⊆ B`. -/
theorem stabilizer_le_stabilizer_iff {C : Set Ω} (hB : IsBlock A B) (hωB : ω₀ ∈ B)
    (hC : IsBlock A C) (hωC : ω₀ ∈ C) : stabilizer A C ≤ stabilizer A B ↔ C ⊆ B :=
  (block_stabilizerOrderIso A ω₀).le_iff_le (x := ⟨C, hωC, hC⟩) (y := ⟨B, hωB, hB⟩)

/-- A block `B` through `ω₀` is a minimal nontrivial block through `ω₀` exactly when
`A_{ω₀} ⋖ A_B` and `A_B ≠ A`. -/
theorem isMinimalBlock_iff (hB : IsBlock A B) (hω₀ : ω₀ ∈ B) :
    IsMinimalBlock A ω₀ B ↔ stabilizer A ω₀ ⋖ stabilizer A B ∧ stabilizer A B ≠ ⊤ := by
  have hle : stabilizer A ω₀ ≤ stabilizer A B := hB.stabilizer_le hω₀
  constructor
  · intro hmin
    have hnt := hmin.not_isTrivialBlock
    rw [IsTrivialBlock, not_or, subsingleton_iff_stabilizer_eq hB hω₀,
      eq_univ_iff_stabilizer_eq_top hB hω₀] at hnt
    refine ⟨⟨lt_of_le_of_ne hle (Ne.symm hnt.1), fun H h₁ h₂ => ?_⟩, hnt.2⟩
    have hC := IsBlock.of_orbit h₁.le
    have hωC : ω₀ ∈ orbit H ω₀ := mem_orbit_self ω₀
    have hstab : stabilizer A (orbit H ω₀) = H := stabilizer_orbit_eq h₁.le
    have hCB : orbit H ω₀ ⊆ B := by
      rw [← stabilizer_le_stabilizer_iff hB hω₀ hC hωC, hstab]
      exact h₂.le
    have hCnt : ¬IsTrivialBlock (orbit H ω₀) := by
      rw [IsTrivialBlock, not_or, subsingleton_iff_stabilizer_eq hC hωC,
        eq_univ_iff_stabilizer_eq_top hC hωC, hstab]
      exact ⟨h₁.ne', (h₂.trans_le le_top).ne⟩
    have hCeq := hmin.eq_of_subset hC hCnt hωC hCB
    rw [hCeq] at hstab
    exact h₂.ne hstab.symm
  · rintro ⟨hcov, htop⟩
    refine ⟨hB, ?_, hω₀, fun C hC hCnt hωC hCB => ?_⟩
    · rw [IsTrivialBlock, not_or, subsingleton_iff_stabilizer_eq hB hω₀,
        eq_univ_iff_stabilizer_eq_top hB hω₀]
      exact ⟨hcov.lt.ne', htop⟩
    · rw [IsTrivialBlock, not_or, subsingleton_iff_stabilizer_eq hC hωC] at hCnt
      have hCle : stabilizer A C ≤ stabilizer A B :=
        (stabilizer_le_stabilizer_iff hB hω₀ hC hωC).mpr hCB
      have hlt : stabilizer A ω₀ < stabilizer A C :=
        lt_of_le_of_ne (hC.stabilizer_le hωC) (Ne.symm hCnt.1)
      have hCB' : stabilizer A C = stabilizer A B :=
        by_contra fun hne => hcov.2 hlt (lt_of_le_of_ne hCle hne)
      rw [← hC.orbit_stabilizer_eq hωC, ← hB.orbit_stabilizer_eq hω₀, hCB']

/-- For a subgroup `H` with `A_{ω₀} ⋖ H < A`, the orbit `H • ω₀` is a minimal nontrivial block
through `ω₀`. -/
theorem isMinimalBlock_orbit {H : Subgroup A} (hH : stabilizer A ω₀ ⋖ H) (hH' : H ≠ ⊤) :
    IsMinimalBlock A ω₀ (orbit H ω₀) := by
  rw [isMinimalBlock_iff (IsBlock.of_orbit hH.le) (mem_orbit_self ω₀), stabilizer_orbit_eq hH.le]
  exact ⟨hH, hH'⟩

end Stabilizer

/-- For `A_{ω₀} ≤ H`, the block `H • ω₀` has `[A : H]` translates. -/
theorem card_blockSystem_orbit {ω₀ : Ω} {H : Subgroup A} (hH : stabilizer A ω₀ ≤ H) :
    Nat.card (blockSystem A (orbit H ω₀)) = H.index := by
  rw [card_blockSystem, stabilizer_orbit_eq hH]

/-- A finite transitive action that is not primitive has a minimal nontrivial block through every
point. -/
theorem exists_isMinimalBlock [Finite Ω] [IsPretransitive A Ω] (hA : ¬IsPreprimitive A Ω)
    (ω₀ : Ω) : ∃ B, IsMinimalBlock A ω₀ B := by
  have h : {B : Set Ω | IsBlock A B ∧ ¬IsTrivialBlock B ∧ ω₀ ∈ B}.Nonempty := by
    by_contra! h
    refine hA (IsPreprimitive.of_isTrivialBlock_base ω₀ fun {B} hω hB => ?_)
    by_contra ht
    exact h.subset ⟨hB, ht, hω⟩
  obtain ⟨B, ⟨hB, ht, hω⟩, hmin⟩ := wellFounded_lt.has_min _ h
  exact ⟨B, hB, ht, hω, fun C hC hCt hCω hCB =>
    by_contra fun hne => hmin C ⟨hC, hCt, hCω⟩ (lt_of_le_of_ne hCB hne)⟩

/-- A finite transitive action that is not primitive has, for every point `ω₀`, a subgroup `H` with
`A_{ω₀} ⋖ H < A`. -/
theorem exists_covBy_stabilizer [Finite Ω] [IsPretransitive A Ω] (hA : ¬IsPreprimitive A Ω)
    (ω₀ : Ω) : ∃ H : Subgroup A, stabilizer A ω₀ ⋖ H ∧ H ≠ ⊤ := by
  obtain ⟨B, hB⟩ := exists_isMinimalBlock hA ω₀
  exact ⟨stabilizer A B, (isMinimalBlock_iff hB.isBlock hB.mem).mp hB⟩

namespace IsMinimalBlock

variable {ω₀ : Ω} {B : Set Ω} (hB : IsMinimalBlock A ω₀ B)
include hB

/-- A minimal block is nonempty. -/
theorem nonempty : B.Nonempty :=
  ⟨ω₀, hB.mem⟩

/-- A minimal block has two points. -/
theorem nontrivial : B.Nontrivial :=
  Set.not_subsingleton_iff.mp fun h => hB.not_isTrivialBlock (Or.inl h)

/-- A minimal block is not all of `Ω`. -/
theorem ne_univ : B ≠ Set.univ :=
  fun h => hB.not_isTrivialBlock (Or.inr h)

/-- The canonical labelling `(Σ_B, β_B, B)` of a minimal block of a transitive action. -/
noncomputable abbrev canonicalLabelling [IsPretransitive A Ω] :
    LabelledBlockSystem A Ω (blockSystem A B) :=
  Erdos1162.canonicalLabelling hB.isBlock hB.nonempty

/-- The setwise stabilizer `A_B` of a minimal block of a transitive action is primitive on `B`. -/
theorem isPreprimitive_stabilizer [IsPretransitive A Ω] : IsPreprimitive (stabilizer A B) B := by
  have := isPretransitive_stabilizer_of_isBlock hB.isBlock
  refine IsPreprimitive.of_isTrivialBlock_base ⟨ω₀, hB.mem⟩ fun {C'} hω hC' => ?_
  have hC : IsBlock A (Subtype.val '' C') := by
    rw [isBlock_iff_smul_eq_of_mem]
    rintro a _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have ha : a ∈ stabilizer A B := hB.isBlock.smul_eq_of_mem x.2 (hxy ▸ y.2)
    have hy' : y = (⟨a, ha⟩ : stabilizer A B) • x := Subtype.ext hxy
    have hC'a : (⟨a, ha⟩ : stabilizer A B) • C' = C' := hC'.smul_eq_of_mem hx (hy' ▸ hy)
    calc a • Subtype.val '' C' = Subtype.val '' ((⟨a, ha⟩ : stabilizer A B) • C') := by
          rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
          rfl
      _ = Subtype.val '' C' := by rw [hC'a]
  have hCB : Subtype.val '' C' ⊆ B := Subtype.coe_image_subset B C'
  by_cases hCt : IsTrivialBlock (Subtype.val '' C')
  · rcases hCt with hCt | hCt
    · exact Or.inl (Subtype.val_injective.subsingleton_image_iff.mp hCt)
    · exact absurd (Set.eq_univ_of_univ_subset (hCt ▸ hCB)) hB.ne_univ
  · have hCeq := hB.eq_of_subset hC hCt ⟨_, hω, rfl⟩ hCB
    right
    apply Set.image_injective.mpr Subtype.val_injective
    rw [hCeq, Set.image_univ, Subtype.range_coe]

/-- The group `L_B` induced on a minimal block `B` of a transitive action by its setwise stabilizer
is primitive on `B`. -/
theorem isPreprimitive_inducedGroup [IsPretransitive A Ω] :
    IsPreprimitive (inducedGroup (stabilizer A B) B) B :=
  isPreprimitive_inducedGroup_iff.mpr hB.isPreprimitive_stabilizer

/-- The group induced on the base block of the canonical labelling of a minimal block is primitive
on that base block. -/
theorem isPreprimitive_inducedGroup_canonicalLabelling [IsPretransitive A Ω] :
    IsPreprimitive (inducedGroup (stabilizer A hB.canonicalLabelling.baseBlock)
      hB.canonicalLabelling.baseBlock) hB.canonicalLabelling.baseBlock :=
  hB.isPreprimitive_inducedGroup

/-- The degree product `|B| |Σ_B| = |Ω|` for a minimal block of a transitive action. -/
theorem card_mul_card_blockSystem [IsPretransitive A Ω] :
    Nat.card B * Nat.card (blockSystem A B) = Nat.card Ω :=
  Erdos1162.card_mul_card_blockSystem hB.isBlock hB.nonempty

variable [Finite Ω]

/-- A minimal block has at least two points. -/
theorem two_le_card : 2 ≤ Nat.card B := by
  rw [Nat.card_coe_set_eq]
  exact Set.one_lt_ncard_iff_nontrivial.mpr hB.nontrivial

/-- A minimal block has fewer points than `Ω`. -/
theorem card_lt_card : Nat.card B < Nat.card Ω := by
  rw [Nat.card_coe_set_eq]
  exact Set.ncard_lt_card hB.ne_univ

/-- A minimal block of a transitive action has at least two translates. -/
theorem two_le_card_blockSystem [IsPretransitive A Ω] : 2 ≤ Nat.card (blockSystem A B) := by
  by_contra! h
  have h₁ := hB.card_lt_card
  rw [← hB.card_mul_card_blockSystem] at h₁
  have h₂ : Nat.card B * Nat.card (blockSystem A B) ≤ Nat.card B * 1 :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt_succ h)
  omega

/-- A minimal block of a transitive action has fewer translates than `Ω` has points. -/
theorem card_blockSystem_lt_card [IsPretransitive A Ω] :
    Nat.card (blockSystem A B) < Nat.card Ω := by
  rw [← hB.card_mul_card_blockSystem]
  have h₁ := hB.two_le_card
  have h₂ := hB.two_le_card_blockSystem
  calc Nat.card (blockSystem A B) < 2 * Nat.card (blockSystem A B) := by omega
    _ ≤ Nat.card B * Nat.card (blockSystem A B) := Nat.mul_le_mul_right _ h₁

end IsMinimalBlock

end Erdos1162

module

public import Erdos1162.BlockSystem
public import Erdos1162.InducedGroup

/-!
# Labelled block systems

A labelled block system of an action of `A` on `Ω` consists of a set `X` of labels on which `A`
acts, an equivariant block map `b : Ω → X` and a base label `x₀`. Its base block is the fibre
`B₀ = b⁻¹(x₀)`. When `Ω` is nonempty and `A` is transitive on `X`, the map `b` is onto, its fibres
are the translates of `B₀`, and they correspond equivariantly to the labels. The setwise stabilizer
of `B₀` is the stabilizer `A_{x₀}` of the base label.

The group induced on the labels is `T = inducedGroup A X`, with `τ = toInducedGroup A X`. The group
induced on the base block is `L = inducedGroup (stabilizer A B₀) B₀`, with
`r = toInducedGroup (stabilizer A B₀) B₀`, the restriction homomorphism of the setwise stabilizer
`A_{x₀} = A_{B₀}`.

A nonempty block `B` of a transitive action has the canonical labelling `(Σ_B, β_B, B)`, whose base
block is `B` and whose base label is `B` as a point of `Σ_B`. The base block is stored as data, so
that this holds by definition: the induced groups of the canonical labelling are those of `B`.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1162

/-- A labelled block system of an action of `A` on `Ω`, labelled by a set `X` on which `A` acts
(transitively, in the results that need it): an equivariant block map `b : Ω → X`, a base label
`x₀`, and the base block `B₀ = b⁻¹(x₀)`. -/
structure LabelledBlockSystem (A Ω X : Type*) [Group A] [MulAction A Ω] [MulAction A X] where
  /-- The equivariant block map `b : Ω → X`, with `b (a • ω) = a • b ω`. -/
  blockMap : Ω →[A] X
  /-- The base label `x₀`. -/
  baseLabel : X
  /-- The base block `B₀`. -/
  baseBlock : Set Ω
  /-- The base block is the fibre `b⁻¹(x₀)` of the block map over the base label. -/
  baseBlock_eq_preimage : baseBlock = blockMap ⁻¹' {baseLabel}

namespace LabelledBlockSystem

variable {A Ω X : Type*} [Group A] [MulAction A Ω] [MulAction A X]

/-- The labelled block system with block map `b` and base label `x₀`, whose base block is the fibre
`b⁻¹(x₀)`. -/
def ofBlockMap (b : Ω →[A] X) (x₀ : X) : LabelledBlockSystem A Ω X :=
  ⟨b, x₀, b ⁻¹' {x₀}, rfl⟩

variable (S : LabelledBlockSystem A Ω X)

/-- A point lies in the base block exactly when the block map sends it to the base label. -/
theorem mem_baseBlock_iff {ω : Ω} : ω ∈ S.baseBlock ↔ S.blockMap ω = S.baseLabel := by
  rw [S.baseBlock_eq_preimage]
  rfl

/-- Translating the fibre over `x` by `a` gives the fibre over `a • x`:
`a • b⁻¹(x) = b⁻¹(a • x)`. -/
theorem smul_preimage_blockMap (a : A) (x : X) :
    a • (S.blockMap ⁻¹' {x}) = S.blockMap ⁻¹' {a • x} := by
  ext ω
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, map_smul, inv_smul_eq_iff]

/-- Each fibre of the block map is a block. -/
theorem isBlock_preimage_blockMap (x : X) : IsBlock A (S.blockMap ⁻¹' {x}) :=
  IsBlock.singleton.preimage S.blockMap

/-- The base block is a block. -/
theorem isBlock_baseBlock : IsBlock A S.baseBlock :=
  S.baseBlock_eq_preimage ▸ S.isBlock_preimage_blockMap S.baseLabel

/-- The block map is onto when `Ω` is nonempty and `A` is transitive on `X`. -/
theorem blockMap_surjective [Nonempty Ω] [IsPretransitive A X] :
    Function.Surjective S.blockMap := by
  intro x
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  obtain ⟨a, ha⟩ := exists_smul_eq A (S.blockMap ω) x
  exact ⟨a • ω, by rw [map_smul, ha]⟩

/-- Each fibre of the block map is nonempty when `Ω` is nonempty and `A` is transitive on `X`. -/
theorem preimage_blockMap_nonempty [Nonempty Ω] [IsPretransitive A X] (x : X) :
    (S.blockMap ⁻¹' {x}).Nonempty :=
  S.blockMap_surjective x

/-- The base block is nonempty when `Ω` is nonempty and `A` is transitive on `X`. -/
theorem baseBlock_nonempty [Nonempty Ω] [IsPretransitive A X] : S.baseBlock.Nonempty :=
  S.baseBlock_eq_preimage ▸ S.preimage_blockMap_nonempty S.baseLabel

include S in
/-- The labels are finite when `Ω` is finite and nonempty and `A` is transitive on `X`. -/
theorem finite_of_finite_points [Finite Ω] [Nonempty Ω] [IsPretransitive A X] : Finite X :=
  Finite.of_surjective _ S.blockMap_surjective

include S in
/-- The labels are finite when `A` is finite and transitive on `X`. -/
theorem finite_of_finite_group [Finite A] [IsPretransitive A X] : Finite X :=
  Finite.of_surjective (· • S.baseLabel) (exists_smul_eq A S.baseLabel)

/-- The translate `a • B₀` of the base block is the fibre over `a • x₀`. -/
theorem smul_baseBlock (a : A) : a • S.baseBlock = S.blockMap ⁻¹' {a • S.baseLabel} := by
  rw [S.baseBlock_eq_preimage, smul_preimage_blockMap]

/-- When `A` is transitive on `X`, the fibres of the block map are the translates of the base
block. -/
theorem range_preimage_blockMap [IsPretransitive A X] :
    Set.range (fun x => S.blockMap ⁻¹' {x}) = blockSystem A S.baseBlock := by
  ext Δ
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := exists_smul_eq A S.baseLabel x
    exact ⟨a, S.smul_baseBlock a⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a • S.baseLabel, (S.smul_baseBlock a).symm⟩

/-- An element fixing the base label stabilizes the base block. -/
theorem mem_stabilizer_baseBlock_of_smul_eq {a : A} (ha : a • S.baseLabel = S.baseLabel) :
    a ∈ stabilizer A S.baseBlock := by
  rw [mem_stabilizer_iff, S.smul_baseBlock, ha, ← S.baseBlock_eq_preimage]

/-- The setwise stabilizer `A_{B₀}` of the base block is the stabilizer `A_{x₀}` of the base
label. -/
theorem stabilizer_baseBlock [Nonempty Ω] [IsPretransitive A X] :
    stabilizer A S.baseBlock = stabilizer A S.baseLabel := by
  ext a
  refine ⟨fun ha => ?_, S.mem_stabilizer_baseBlock_of_smul_eq⟩
  obtain ⟨ω, hω⟩ := S.baseBlock_nonempty
  have haω : a • ω ∈ S.baseBlock := (mem_stabilizer_iff.mp ha) ▸ Set.smul_mem_smul_set hω
  rw [S.mem_baseBlock_iff] at hω haω
  rw [mem_stabilizer_iff, ← hω, ← map_smul, haω, hω]

/-- When `A` is transitive on `Ω`, the setwise stabilizer `A_{B₀}` of the base block is transitive
on the base block. -/
instance isPretransitive_stabilizer_baseBlock [IsPretransitive A Ω] :
    IsPretransitive (stabilizer A S.baseBlock) S.baseBlock :=
  isPretransitive_stabilizer_of_isBlock S.isBlock_baseBlock

/-- The fibre of the block map over a label, as a point of the block system of the base block. -/
theorem preimage_blockMap_mem_blockSystem [IsPretransitive A X] (x : X) :
    S.blockMap ⁻¹' {x} ∈ blockSystem A S.baseBlock :=
  S.range_preimage_blockMap ▸ ⟨x, rfl⟩

/-- The map from the labels to the translates of the base block sending `x` to the fibre `b⁻¹(x)`
is a bijection. -/
theorem bijective_preimage_blockMap [Nonempty Ω] [IsPretransitive A X] :
    Function.Bijective fun x : X => (⟨S.blockMap ⁻¹' {x},
      S.preimage_blockMap_mem_blockSystem x⟩ : blockSystem A S.baseBlock) := by
  refine ⟨fun x y h => ?_, fun Δ => ?_⟩
  · obtain ⟨ω, hω⟩ := S.preimage_blockMap_nonempty x
    have hxy : S.blockMap ⁻¹' {x} = S.blockMap ⁻¹' {y} := congrArg Subtype.val h
    have hω' : ω ∈ S.blockMap ⁻¹' {y} := hxy ▸ hω
    exact (hω : S.blockMap ω = x).symm.trans hω'
  · have hΔ : (Δ : Set Ω) ∈ Set.range fun x => S.blockMap ⁻¹' {x} := by
      rw [S.range_preimage_blockMap]
      exact Δ.2
    obtain ⟨x, hx⟩ := hΔ
    exact ⟨x, Subtype.ext hx⟩

/-- The equivariant bijection from the block system `Σ_{B₀}` of the base block onto the labels,
sending each translate `Δ` of `B₀` to the common value of the block map on `Δ`. -/
noncomputable def blockSystemEquiv [Nonempty Ω] [IsPretransitive A X] :
    blockSystem A S.baseBlock ≃ X :=
  (Equiv.ofBijective _ S.bijective_preimage_blockMap).symm

/-- The translate of `B₀` corresponding to the label `x` is the fibre `b⁻¹(x)`. -/
@[simp]
theorem coe_blockSystemEquiv_symm_apply [Nonempty Ω] [IsPretransitive A X] (x : X) :
    (S.blockSystemEquiv.symm x : Set Ω) = S.blockMap ⁻¹' {x} :=
  rfl

/-- The bijection `Σ_{B₀} ≃ X` sends a translate `Δ` to the value of the block map at any point of
`Δ`. -/
theorem blockSystemEquiv_apply_of_mem [Nonempty Ω] [IsPretransitive A X]
    {Δ : blockSystem A S.baseBlock} {ω : Ω} (hω : ω ∈ (Δ : Set Ω)) :
    S.blockSystemEquiv Δ = S.blockMap ω := by
  rw [← Equiv.eq_symm_apply]
  refine (blockContaining_eq_of_mem S.isBlock_baseBlock hω).symm.trans
    (blockContaining_eq_of_mem S.isBlock_baseBlock ?_)
  rw [coe_blockSystemEquiv_symm_apply]
  rfl

/-- The bijection `Σ_{B₀} ≃ X` sends the translate `β_{B₀}(ω)` containing `ω` to `b(ω)`. -/
theorem blockSystemEquiv_blockContaining [Nonempty Ω] [IsPretransitive A X] (ω : Ω) :
    S.blockSystemEquiv (blockContaining A S.baseBlock ω) = S.blockMap ω := by
  have hω : ω ∈ (S.blockSystemEquiv.symm (S.blockMap ω) : Set Ω) := by
    rw [coe_blockSystemEquiv_symm_apply]
    rfl
  rw [blockContaining_eq_of_mem S.isBlock_baseBlock hω, Equiv.apply_symm_apply]

/-- The bijection `Σ_{B₀} ≃ X` is equivariant. -/
theorem blockSystemEquiv_smul [Nonempty Ω] [IsPretransitive A X] (a : A)
    (Δ : blockSystem A S.baseBlock) :
    S.blockSystemEquiv (a • Δ) = a • S.blockSystemEquiv Δ := by
  rw [← Equiv.eq_symm_apply]
  apply Subtype.ext
  rw [coe_blockSystemEquiv_symm_apply, ← smul_preimage_blockMap, orbit.coe_smul,
    ← coe_blockSystemEquiv_symm_apply, Equiv.symm_apply_apply]

end LabelledBlockSystem

variable {A Ω : Type*} [Group A] [MulAction A Ω] [IsPretransitive A Ω] {B : Set Ω}

/-- The canonical labelling `(Σ_B, β_B, B)` of a nonempty block `B` of a transitive action: the
labels are the translates of `B`, the block map sends `ω` to the translate `β_B(ω)` containing it,
the base label is `B` as a point of `Σ_B`, and the base block is `B`. -/
noncomputable def canonicalLabelling (hB : IsBlock A B) (hne : B.Nonempty) :
    LabelledBlockSystem A Ω (blockSystem A B) where
  blockMap := ⟨blockContaining A B, blockContaining_smul hB hne⟩
  baseLabel := blockSystem.baseBlock A B
  baseBlock := B
  baseBlock_eq_preimage := (preimage_blockContaining_baseBlock hB hne).symm

variable (hB : IsBlock A B) (hne : B.Nonempty)

/-- The block map of the canonical labelling of `B` is `β_B`. -/
@[simp]
theorem canonicalLabelling_blockMap_apply (ω : Ω) :
    (canonicalLabelling hB hne).blockMap ω = blockContaining A B ω :=
  rfl

/-- The base label of the canonical labelling of `B` is `B`, as a point of `Σ_B`. -/
@[simp]
theorem canonicalLabelling_baseLabel :
    (canonicalLabelling hB hne).baseLabel = blockSystem.baseBlock A B :=
  rfl

/-- The base block of the canonical labelling of `B` is `B`. -/
@[simp]
theorem canonicalLabelling_baseBlock : (canonicalLabelling hB hne).baseBlock = B :=
  rfl

/-- The stabilizer of the base label of the canonical labelling of `B` is the setwise stabilizer
`A_B`. -/
theorem stabilizer_canonicalLabelling_baseLabel :
    stabilizer A (canonicalLabelling hB hne).baseLabel = stabilizer A B :=
  blockSystem.stabilizer_baseBlock B

/-- The group induced on the base block of the canonical labelling of `B` is the group `L_B`
induced on `B` by its setwise stabilizer. -/
theorem inducedGroup_canonicalLabelling :
    inducedGroup (stabilizer A (canonicalLabelling hB hne).baseBlock)
      (canonicalLabelling hB hne).baseBlock = inducedGroup (stabilizer A B) B :=
  rfl

end Erdos1162

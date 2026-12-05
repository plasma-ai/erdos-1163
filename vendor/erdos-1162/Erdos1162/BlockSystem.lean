module

public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-!
# Block systems of translates

A block `B` of an action of `A` on `Ω` is a set whose translates `a • B` are equal to `B` or
disjoint from it (`MulAction.IsBlock`). Its translates form the block system `Σ_B`, the orbit of `B`
under the pointwise action of `A` on the subsets of `Ω`. The group `A` acts transitively on `Σ_B`,
and the stabilizer of the base block `B` is the setwise stabilizer `A_B`. When `A` is transitive
and `B` is a nonempty block, every point `ω` lies in exactly one translate `β_B(ω)`, and the map
`β_B : Ω → Σ_B` is equivariant and onto.

Blocks through a point `ω₀` correspond to subgroups containing the stabilizer `A_{ω₀}`, through
`B ↦ A_B` and `H ↦ H • ω₀` (`MulAction.block_stabilizerOrderIso`), with `|B| = [A_B : A_{ω₀}]` and
`|Σ_B| = [A : A_B]`.

The pointwise action of `A` on `Set Ω` is scoped, so statements about setwise stabilizers and block
systems need `open scoped Pointwise`. Decidable equality of translates comes classically from
Mathlib.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1162

variable (A : Type*) {Ω : Type*} [Group A] [MulAction A Ω]

/-- The block system `Σ_B = {a • B | a ∈ A}` of translates of `B`: the orbit of `B` under the
pointwise action of `A` on the subsets of `Ω`, on which `A` acts by `a • Δ`. -/
abbrev blockSystem (B : Set Ω) : Set (Set Ω) :=
  orbit A B

/-- The base block `B`, as a point of its block system `Σ_B`. -/
def blockSystem.baseBlock (B : Set Ω) : blockSystem A B :=
  ⟨B, mem_orbit_self B⟩

open Classical in
/-- The block `β_B(ω)` of `Σ_B` containing `ω`: a translate `a • B` containing `ω` when there is
one, and `B` otherwise. For a nonempty block of a transitive action it is the unique translate of
`B` containing `ω` (`Erdos1162.blockContaining_eq_iff`). -/
noncomputable def blockContaining (B : Set Ω) (ω : Ω) : blockSystem A B :=
  if h : ∃ a : A, ω ∈ a • B then ⟨h.choose • B, mem_orbit B h.choose⟩
  else blockSystem.baseBlock A B

/-- The block system of a set is nonempty: it contains the base block. -/
instance blockSystem.nonempty (B : Set Ω) : Nonempty (blockSystem A B) :=
  ⟨blockSystem.baseBlock A B⟩

/-- The block system of a set is finite when the group is finite. -/
instance blockSystem.finite [Finite A] (B : Set Ω) : Finite (blockSystem A B) :=
  Finite.Set.finite_range _

/-- The group acts transitively on the block system of a set. -/
theorem isPretransitive_blockSystem (B : Set Ω) : IsPretransitive A (blockSystem A B) :=
  inferInstance

variable {A}

/-- The base block of `Σ_B`, as a subset of `Ω`, is `B`. -/
@[simp]
theorem blockSystem.coe_baseBlock (B : Set Ω) : (blockSystem.baseBlock A B : Set Ω) = B :=
  rfl

/-- The stabilizer of the base block in the action on `Σ_B` is the setwise stabilizer `A_B`. -/
@[simp]
theorem blockSystem.stabilizer_baseBlock (B : Set Ω) :
    stabilizer A (blockSystem.baseBlock A B) = stabilizer A B := by
  ext a
  simp only [mem_stabilizer_iff, Subtype.ext_iff, orbit.coe_smul, blockSystem.coe_baseBlock]

variable {B : Set Ω}

/-- Each translate of a block is a block. -/
theorem isBlock_of_mem_blockSystem (hB : IsBlock A B) {Δ : Set Ω} (hΔ : Δ ∈ blockSystem A B) :
    IsBlock A Δ := by
  obtain ⟨a, rfl⟩ := hΔ
  exact hB.translate a

/-- The translates of a nonempty block of a transitive action form a block system: a partition of
`Ω` into blocks. -/
theorem isBlockSystem_blockSystem [IsPretransitive A Ω] (hB : IsBlock A B) (hne : B.Nonempty) :
    IsBlockSystem A (blockSystem A B) :=
  hB.isBlockSystem hne

/-- If `ω` lies in a translate `Δ` of the block `B`, then `Δ` is the block `β_B(ω)`. -/
theorem blockContaining_eq_of_mem (hB : IsBlock A B) {ω : Ω} {Δ : blockSystem A B}
    (hω : ω ∈ (Δ : Set Ω)) : blockContaining A B ω = Δ := by
  obtain ⟨_, a, rfl⟩ := Δ
  have h : ∃ a : A, ω ∈ a • B := ⟨a, hω⟩
  rw [blockContaining, dite_eq_left h]
  exact Subtype.ext (hB.smul_eq_smul_of_nonempty ⟨ω, h.choose_spec, hω⟩)

/-- In a transitive action, every point `ω` lies in `β_B(ω)` when `B` is nonempty. -/
theorem mem_blockContaining [IsPretransitive A Ω] (hne : B.Nonempty) (ω : Ω) :
    ω ∈ (blockContaining A B ω : Set Ω) := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨a, rfl⟩ := exists_smul_eq A b ω
  have h : ∃ a' : A, a • b ∈ a' • B := ⟨a, Set.smul_mem_smul_set hb⟩
  rw [blockContaining, dite_eq_left h]
  exact h.choose_spec

/-- For a nonempty block of a transitive action, `β_B(ω)` is the unique translate of `B`
containing `ω`. -/
theorem blockContaining_eq_iff [IsPretransitive A Ω] (hB : IsBlock A B) (hne : B.Nonempty)
    {ω : Ω} {Δ : blockSystem A B} : blockContaining A B ω = Δ ↔ ω ∈ (Δ : Set Ω) :=
  ⟨fun h => h ▸ mem_blockContaining hne ω, blockContaining_eq_of_mem hB⟩

/-- The map `β_B` is equivariant: `β_B(a • ω) = a • β_B(ω)`. -/
theorem blockContaining_smul [IsPretransitive A Ω] (hB : IsBlock A B) (hne : B.Nonempty) (a : A)
    (ω : Ω) : blockContaining A B (a • ω) = a • blockContaining A B ω :=
  blockContaining_eq_of_mem hB (by
    rw [orbit.coe_smul]
    exact Set.smul_mem_smul_set (mem_blockContaining hne ω))

/-- The map `β_B` is onto `Σ_B` when `B` is a nonempty block. -/
theorem blockContaining_surjective (hB : IsBlock A B) (hne : B.Nonempty) :
    Function.Surjective (blockContaining A B) := by
  rintro ⟨_, a, rfl⟩
  obtain ⟨b, hb⟩ := hne
  exact ⟨a • b, blockContaining_eq_of_mem hB (Set.smul_mem_smul_set hb)⟩

/-- A point lies in the nonempty block `B` exactly when `β_B(ω)` is the base block `B`. -/
theorem blockContaining_eq_baseBlock_iff [IsPretransitive A Ω] (hB : IsBlock A B)
    (hne : B.Nonempty) {ω : Ω} : blockContaining A B ω = blockSystem.baseBlock A B ↔ ω ∈ B :=
  blockContaining_eq_iff hB hne

/-- The fibre of `β_B` over the base block is `B`. -/
theorem preimage_blockContaining_baseBlock [IsPretransitive A Ω] (hB : IsBlock A B)
    (hne : B.Nonempty) : blockContaining A B ⁻¹' {blockSystem.baseBlock A B} = B :=
  Set.ext fun _ => blockContaining_eq_baseBlock_iff hB hne

/-- The setwise stabilizer `A_B` of a block of a transitive action is transitive on `B`. -/
theorem isPretransitive_stabilizer_of_isBlock [IsPretransitive A Ω] (hB : IsBlock A B) :
    IsPretransitive (stabilizer A B) B where
  exists_smul_eq ω ω' := by
    have h : (ω' : Ω) ∈ orbit (stabilizer A B) (ω : Ω) := by
      rw [hB.orbit_stabilizer_eq ω.2]
      exact ω'.2
    obtain ⟨a, ha⟩ := h
    exact ⟨a, Subtype.ext ha⟩

/-- The order isomorphism of the blocks through `ω₀` with the subgroups containing `A_{ω₀}` sends
a block `B` to its setwise stabilizer `A_B`. -/
@[simp]
theorem coe_block_stabilizerOrderIso_apply [IsPretransitive A Ω] (ω₀ : Ω)
    (B : {B : Set Ω // ω₀ ∈ B ∧ IsBlock A B}) :
    (block_stabilizerOrderIso A ω₀ B : Subgroup A) = stabilizer A (B : Set Ω) :=
  rfl

/-- The inverse of the order isomorphism of blocks with subgroups sends `H` to the orbit
`H • ω₀`. -/
@[simp]
theorem coe_block_stabilizerOrderIso_symm_apply [IsPretransitive A Ω] (ω₀ : Ω)
    (H : Set.Ici (stabilizer A ω₀)) :
    ((block_stabilizerOrderIso A ω₀).symm H : Set Ω) = orbit (H : Subgroup A) ω₀ :=
  rfl

/-- `|B| = [A_B : A_ω]` for a block `B` of a transitive action and a point `ω ∈ B`. -/
theorem card_block_eq_relIndex [IsPretransitive A Ω] (hB : IsBlock A B) {ω : Ω} (hω : ω ∈ B) :
    Nat.card B = (stabilizer A ω).relIndex (stabilizer A B) :=
  hB.ncard_block_eq_relIndex hω

/-- `|Σ_B| = [A : A_B]`. -/
theorem card_blockSystem (B : Set Ω) : Nat.card (blockSystem A B) = (stabilizer A B).index :=
  (index_stabilizer A B).symm

/-- `|H • ω| = [H : A_ω]` for a subgroup `H` and a point `ω`. -/
theorem card_orbit_eq_relIndex (H : Subgroup A) (ω : Ω) :
    Nat.card (orbit H ω) = (stabilizer A ω).relIndex H := by
  have key : (stabilizer A ω).subgroupOf H = stabilizer H ω := by
    ext
    rfl
  rw [Subgroup.relIndex, key, index_stabilizer, Nat.card_coe_set_eq]

end Erdos1162

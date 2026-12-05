module

public import Erdos1162.MinimalBlock
public import Mathlib.GroupTheory.GroupAction.Pointwise
public import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# Transport of blocks along an equivariant bijection

Let `f : A →* A'` be a surjective homomorphism and `e : Ω ≃ Ω'` a bijection with
`e (a • ω) = f a • e ω`. Then `e` carries blocks to blocks, nontrivial blocks to nontrivial blocks
and minimal nontrivial blocks through `ω₀` to minimal nontrivial blocks through `e ω₀`, and a
transitive action to a transitive action. It induces a bijection `Δ ↦ e(Δ)` from the block system
`Σ_B` onto `Σ_{e(B)}` compatible with the maps `β`, so block sizes and numbers of blocks agree.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1162

variable {A Ω A' Ω' : Type*} [Group A] [MulAction A Ω] [Group A'] [MulAction A' Ω']
  {f : A →* A'} {e : Ω ≃ Ω'} (he : ∀ a ω, e (a • ω) = f a • e ω)

include he

/-- An equivariant bijection carries translates to translates: `e(a • C) = f(a) • e(C)`. -/
theorem image_smul_set_of_map_smul (a : A) (C : Set Ω) : e '' (a • C) = f a • e '' C :=
  image_smul_setₛₗ (⟨e, he⟩ : Ω →ₑ[⇑f] Ω') a C

/-- A set is a block for `A` exactly when its image under `e` is a block for `A'`. -/
theorem isBlock_image_iff (hf : Function.Surjective f) {B : Set Ω} :
    IsBlock A' (e '' B) ↔ IsBlock A B := by
  constructor
  · intro h
    have h' := h.preimage (⟨e, he⟩ : Ω →ₑ[⇑f] Ω')
    rwa [show ⇑(⟨e, he⟩ : Ω →ₑ[⇑f] Ω') ⁻¹' (e '' B) = B from e.preimage_image B] at h'
  · exact fun h => h.image (⟨e, he⟩ : Ω →ₑ[⇑f] Ω') hf e.injective

/-- A transitive action is carried to a transitive action. -/
theorem isPretransitive_of_map_smul [IsPretransitive A Ω] : IsPretransitive A' Ω' :=
  IsPretransitive.of_surjective_map (f := (⟨e, he⟩ : Ω →ₑ[⇑f] Ω')) e.surjective inferInstance

omit he in
/-- A set is a trivial block exactly when its image under a bijection is. -/
theorem isTrivialBlock_image_iff (e : Ω ≃ Ω') {B : Set Ω} :
    IsTrivialBlock (e '' B) ↔ IsTrivialBlock B := by
  unfold IsTrivialBlock
  rw [e.injective.subsingleton_image_iff, ← Set.image_univ_of_surjective e.surjective,
    Set.image_eq_image e.injective]

/-- `B` is a minimal nontrivial block through `ω₀` exactly when `e(B)` is one through `e(ω₀)`. -/
theorem isMinimalBlock_image_iff (hf : Function.Surjective f) {ω₀ : Ω} {B : Set Ω} :
    IsMinimalBlock A' (e ω₀) (e '' B) ↔ IsMinimalBlock A ω₀ B := by
  constructor
  · intro h
    refine ⟨(isBlock_image_iff he hf).mp h.isBlock,
      (isTrivialBlock_image_iff e).not.mp h.not_isTrivialBlock,
      e.injective.mem_set_image.mp h.mem, fun C hC hCt hω hCB => ?_⟩
    exact Set.image_injective.mpr e.injective (h.eq_of_subset ((isBlock_image_iff he hf).mpr hC)
      ((isTrivialBlock_image_iff e).not.mpr hCt) (Set.mem_image_of_mem e hω)
      (Set.image_mono hCB))
  · intro h
    refine ⟨(isBlock_image_iff he hf).mpr h.isBlock,
      (isTrivialBlock_image_iff e).not.mpr h.not_isTrivialBlock, Set.mem_image_of_mem e h.mem,
      fun C hC hCt hω hCB => ?_⟩
    obtain ⟨C, rfl⟩ : ∃ C₀, e '' C₀ = C := ⟨e ⁻¹' C, e.image_preimage C⟩
    rw [h.eq_of_subset ((isBlock_image_iff he hf).mp hC) ((isTrivialBlock_image_iff e).not.mp hCt)
      (e.injective.mem_set_image.mp hω) ((Set.image_subset_image_iff e.injective).mp hCB)]

/-- The bijection `Δ ↦ e(Δ)` from the block system `Σ_B` onto the block system `Σ_{e(B)}`. -/
def blockSystemCongr (hf : Function.Surjective f) (B : Set Ω) :
    blockSystem A B ≃ blockSystem A' (e '' B) where
  toFun Δ := ⟨e '' Δ, by
    obtain ⟨a, ha⟩ := Δ.2
    exact ⟨f a, (image_smul_set_of_map_smul he a B).symm.trans (congrArg (e '' ·) ha)⟩⟩
  invFun Δ := ⟨e ⁻¹' Δ, by
    obtain ⟨a', ha'⟩ := Δ.2
    obtain ⟨a, rfl⟩ := hf a'
    have ha : f a • e '' B = Δ := ha'
    refine ⟨a, ?_⟩
    show a • B = e ⁻¹' Δ
    rw [← ha, ← image_smul_set_of_map_smul he, e.preimage_image]⟩
  left_inv Δ := Subtype.ext (e.preimage_image Δ)
  right_inv Δ := Subtype.ext (e.image_preimage Δ)

/-- The bijection `Σ_B ≃ Σ_{e(B)}` sends `Δ` to `e(Δ)`. -/
@[simp]
theorem coe_blockSystemCongr_apply (hf : Function.Surjective f) {B : Set Ω}
    (Δ : blockSystem A B) : (blockSystemCongr he hf B Δ : Set Ω') = e '' Δ :=
  rfl

/-- The bijection `Σ_B ≃ Σ_{e(B)}` is compatible with the maps `β`:
`β_{e(B)}(e(ω)) = e(β_B(ω))`. -/
theorem blockContaining_image (hf : Function.Surjective f) [IsPretransitive A Ω] {B : Set Ω}
    (hB : IsBlock A B) (hne : B.Nonempty) (ω : Ω) :
    blockContaining A' (e '' B) (e ω) = blockSystemCongr he hf B (blockContaining A B ω) :=
  blockContaining_eq_of_mem ((isBlock_image_iff he hf).mpr hB)
    (Set.mem_image_of_mem e (mem_blockContaining hne ω))

/-- `|Σ_{e(B)}| = |Σ_B|`. -/
theorem card_blockSystem_image (hf : Function.Surjective f) (B : Set Ω) :
    Nat.card (blockSystem A' (e '' B)) = Nat.card (blockSystem A B) :=
  Nat.card_congr (blockSystemCongr he hf B).symm

end Erdos1162

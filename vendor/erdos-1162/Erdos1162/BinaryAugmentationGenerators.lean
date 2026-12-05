module

public import Erdos1162.BinaryKernelAugmentation
import Mathlib.Tactic

/-!
# Augmentation bounds from generator displacements

Let a group `G` act on `I`, and let `M` be a `G`-stable subspace of `I → ZMod 2`. If
`shift g v + v ∈ R` for every `v ∈ M` and every `g` in a generating set for `G`,
`binaryAugmentation_le_of_generators` gives `binaryAugmentation G M ≤ R`.
`binaryAugmentation_le_of_spanning_displacements` requires the same test only on a spanning set of
`M`.
-/

public section

open MulAction

namespace Erdos1162

open BinaryPermutationGeneration

private theorem shift_product {G I : Type} [Group G] [MulAction G I]
    (g h : G) (v : I → ZMod 2) : shift g (shift h v) = shift (g*h) v := by
  funext x
  simp only [shift_apply,mul_inv_rev,mul_smul]

private theorem plus_cancel_binary {I : Type} (u v : I → ZMod 2) : u+v+v=u := by
  funext i
  exact (show ∀ a b : ZMod 2, a+b+b=a by decide +kernel) _ _

/-- For an invariant binary module, testing differences at the original group
generators suffices to bound the entire augmentation. -/
theorem binaryAugmentation_le_of_generators {G I : Type} [Group G] [MulAction G I]
    {M R : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable G M) {J : Type*} (g : J → G)
    (hGen : Subgroup.closure (Set.range g) = ⊤)
    (hR : ∀ j v, v ∈ M → shift (g j) v + v ∈ R) : binaryAugmentation G M ≤ R := by
  let H : Subgroup G :=
    { carrier := {t | ∀ v, v ∈ M → shift t v + v ∈ R}
      one_mem' := by
        intro v _
        have hz : shift (1 : G) v = v := by funext i; simp
        rw [hz,show v+v=0 from by simpa only [zero_add] using plus_cancel_binary 0 v]
        exact R.zero_mem
      mul_mem' := by
        intro x y hx hy v hv
        have hr := R.add_mem (hx (shift y v) (hM y v hv)) (hy v hv)
        have hz : shift y v + shift y v = 0 := by simpa only [zero_add] using plus_cancel_binary 0 (shift y v)
        rw [shift_product,add_assoc, ← add_assoc (shift y v) (shift y v) v,hz,zero_add] at hr
        exact hr
      inv_mem' := by
        intro x hx v hv
        have hr := hx (shift x⁻¹ v) (hM _ v hv)
        rw [shift_product,mul_inv_cancel] at hr
        have he : shift (1 : G) v = v := by funext i; simp
        rwa [he,add_comm] at hr }
  have hH : (⊤ : Subgroup G) ≤ H := by
    rw [← hGen,Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact hR j
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,v⟩,rfl⟩
  exact hH (Subgroup.mem_top t) v.val v.property

/-- A checked set of original vectors spanning the invariant module reduces the
augmentation bound to its displacements under the chosen group generators. -/
theorem binaryAugmentation_le_of_spanning_displacements {G I : Type} [Group G] [MulAction G I]
    {M R : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable G M) {J K : Type*} (g : J → G)
    (hGen : Subgroup.closure (Set.range g) = ⊤) (b : K → I → ZMod 2)
    (hBasis : Submodule.span (ZMod 2) (Set.range b) = M)
    (hR : ∀ j k, shift (g j) (b k) + b k ∈ R) : binaryAugmentation G M ≤ R := by
  apply binaryAugmentation_le_of_generators hM g hGen
  intro j v hv
  let T : Module.End (ZMod 2) (I → ZMod 2) := shift (g j) + LinearMap.id
  have h : M ≤ R.comap T := by
    rw [← hBasis,Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    exact hR j k
  exact h hv

end Erdos1162

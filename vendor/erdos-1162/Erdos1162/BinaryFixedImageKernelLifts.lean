module

public import Erdos1162.FixedImageKernelLifts
public import Erdos1162.SubspaceProduct
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Counting binary subgroup lifts with fixed image and kernel

A basis of a binary submodule generates its underlying subgroup (`binary_basis_closure`), and a
submodule `V` of `Fin t → ZMod 2` has index `2^(t - dim V)` (`binary_submodule_index`). For a
homomorphism `f` from a finite group to `Fin R → ZMod 2` with kernel identified with
`Fin t → ZMod 2`, the subgroups `J` with image `U` and `J ⊓ ker f = N`, where `N` meets the kernel
in `V`, number at most `2^((t - dim V) * dim U)` (`card_binary_fixed_image_kernel_le`).
-/

@[expose] public section

namespace Erdos1162

/-- A basis of a binary submodule also generates its underlying subgroup. -/
theorem binary_basis_closure {R : ℕ} (U : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Subgroup.closure (Set.range (fun i : Fin (Module.finrank (ZMod 2) U) =>
      Multiplicative.ofAdd ((Module.finBasis (ZMod 2) U i).val))) =
      U.toAddSubgroup.toSubgroup := by
  let b := Module.finBasis (ZMod 2) U
  let w := U.subtype ∘ b
  have hspan : Submodule.span (ZMod 2) (Set.range w) = U := by
    rw [show w = U.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hclose : AddSubgroup.closure (Set.range w) = U.toAddSubgroup := by
    apply (AddSubgroup.toZModSubmodule 2).injective
    rw [U.toAddSubgroup_toZModSubmodule]
    apply le_antisymm
    · change AddSubgroup.closure (Set.range w) ≤ U.toAddSubgroup
      exact (AddSubgroup.closure_le _).mpr (fun _ ⟨i, hi⟩ => hi ▸ (b i).property)
    · exact hspan.ge.trans (Submodule.span_le.mpr AddSubgroup.subset_closure)
  rw [← hclose, AddSubgroup.toSubgroup_closure]
  congr 1

/-- The index of a binary submodule in the full additive group. -/
theorem binary_submodule_index {t : ℕ} (V : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    V.toAddSubgroup.toSubgroup.index = 2 ^ (t - Module.finrank (ZMod 2) V) := by
  let d := Module.finrank (ZMod 2) V
  have hd : d ≤ t := by simpa [d, Module.finrank_pi] using V.finrank_le
  have hcV : Nat.card V.toAddSubgroup.toSubgroup = 2 ^ d := by
    change Nat.card V = 2 ^ d
    rw [Nat.card_congr (Module.finBasis (ZMod 2) V).equivFun.toEquiv, Nat.card_fun,
      Nat.card_fin, Nat.card_zmod]
  have hc : Nat.card (Multiplicative (Fin t → ZMod 2)) = 2 ^ t := by
    change Nat.card (Fin t → ZMod 2) = 2 ^ t
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have h := V.toAddSubgroup.toSubgroup.card_mul_index
  rw [hcV, hc] at h
  have hpow : (2:ℕ)^t = 2^d * 2^(t-d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (h.trans hpow)

/-- A fixed k-dimensional binary image and codimension-l kernel intersection
admit at most 2^(k*l) subgroup lifts. -/
theorem card_binary_fixed_image_kernel_le {G : Type*} [Group G] [Finite G]
    {R t : ℕ} (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (Fin t → ZMod 2) ≃* f.ker)
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) (V : Submodule (ZMod 2) (Fin t → ZMod 2))
    (N : Subgroup G) (hV : N.comap f.ker.subtype = V.toAddSubgroup.toSubgroup.map κ.toMonoidHom) :
    Nat.card {J : Subgroup G // J.map f = U.toAddSubgroup.toSubgroup ∧ J ⊓ f.ker = N} ≤
      2 ^ ((t - Module.finrank (ZMod 2) V) * Module.finrank (ZMod 2) U) := by
  have hi : (V.toAddSubgroup.toSubgroup.map κ.toMonoidHom).index =
      V.toAddSubgroup.toSubgroup.index :=
    Subgroup.index_map_of_bijective (f := κ.toMonoidHom) κ.bijective _
  let : CommGroup f.ker := κ.symm.toMonoidHom.commGroupOfInjective κ.symm.injective
  have h := card_fixed_image_kernel_le f U.toAddSubgroup.toSubgroup N _ (binary_basis_closure U)
  rw [← Subgroup.index_eq_card, hV, hi, binary_submodule_index,
    Nat.card_fin, ← pow_mul] at h
  exact h

end Erdos1162

/-- info: 'Erdos1162.card_binary_fixed_image_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.card_binary_fixed_image_kernel_le

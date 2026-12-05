module

public import Erdos1162.TernaryTripleKernel
public import Erdos1162.DiagonalSignSubspaces
public import Erdos1162.CompressedSignImages
public import Erdos1162.OddKernelRestrictedFibre
import Erdos1162.PGroupSubgroupCount
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Linarith

/-!
# Stable ternary kernels over a fixed triple sign image

`tripleCoordinateCharacter_eq_iff` identifies two triple characters exactly when their coordinates
agree on every element of the sign image `B`. For a fixed `2`-group image `B`,
`card_fixed_tripleSignImage_le_product` bounds the number of subgroup lifts by `3^t` times a product
indexed by the classes of equal characters on the `t` triples. The bound `(t+1)·3^⌊(t+1)²/4⌋·3^t`
from `card_fixed_tripleSignImage_le_full` is independent of a choice of sign chart.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

/-- The sign of each triple coordinate on the actual fixed image. -/
def tripleCoordinateCharacter {b t : ℕ} (B : Subgroup (TripleSignProduct b t))
    (i : Fin t) (g : B) : ZMod 3 :=
  tripleSignScalar (g.val.2 i)

theorem tripleCoordinateCharacter_eq_iff {b t : ℕ} (B : Subgroup (TripleSignProduct b t))
    (i j : Fin t) :
    tripleCoordinateCharacter B i = tripleCoordinateCharacter B j ↔ SameTripleSign B i j := by
  constructor
  · intro h x
    exact tripleSignScalar_injective (congrFun h x)
  · intro h
    exact funext fun x => congrArg tripleSignScalar (h x)

private noncomputable def tripleKernelSubmodule (b t : ℕ) :
    Subgroup (tripleSignMap b t).ker → Submodule (ZMod 3) (Fin t → ZMod 3) :=
  fun K => AddSubgroup.toZModSubmodule 3 (AddSubgroup.toSubgroup.symm
    (K.map (ternaryTripleKernelEquiv b t).toMonoidHom))

private theorem tripleKernelSubmodule_injective (b t : ℕ) :
    Function.Injective (tripleKernelSubmodule b t) :=
  (AddSubgroup.toZModSubmodule 3).injective.comp (AddSubgroup.toSubgroup.symm.injective.comp
    (Subgroup.map_injective (ternaryTripleKernelEquiv b t).injective))

private theorem tripleKernelSubmodule_stable {b t : ℕ} (H : Subgroup (SymmetricTripleProduct b t)) :
    ∀ (g : H.map (tripleSignMap b t)) (v : Fin t → ZMod 3),
      v ∈ tripleKernelSubmodule b t (H.subgroupOf (tripleSignMap b t).ker) →
      (fun i => tripleCoordinateCharacter (H.map (tripleSignMap b t)) i g * v i) ∈
        tripleKernelSubmodule b t (H.subgroupOf (tripleSignMap b t).ker) := by
  intro g v hv
  obtain ⟨x, hx, hxg⟩ := g.property
  let e := ternaryTripleKernelEquiv b t
  change Multiplicative.ofAdd v ∈ (H.subgroupOf (tripleSignMap b t).ker).map e.toMonoidHom at hv
  obtain ⟨y, hy, hey⟩ := hv
  change Multiplicative.ofAdd
    (fun i => tripleCoordinateCharacter (H.map (tripleSignMap b t)) i g * v i) ∈
      (H.subgroupOf (tripleSignMap b t).ker).map e.toMonoidHom
  refine ⟨MulAut.conjNormal x y, H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx), ?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  change (e (MulAut.conjNormal x y)).toAdd i =
    tripleSignScalar (g.val.2 i) * v i
  rw [ternaryTripleKernelEquiv_conj, hxg]
  exact congrArg (fun z : Multiplicative (Fin t → ZMod 3) =>
    tripleSignScalar (g.val.2 i) * z.toAdd i) hey

private theorem card_ternary_submodules_le (ι : Type*) [Finite ι] :
    Nat.card (Submodule (ZMod 3) (ι → ZMod 3)) ≤
      (Nat.card ι + 1) * 3 ^ ((Nat.card ι + 1)^2/4) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have e : Submodule (ZMod 3) (ι → ZMod 3) ≃o
      Subgroup (Multiplicative (ι → ZMod 3)) :=
    (AddSubgroup.toZModSubmodule 3).symm.trans AddSubgroup.toSubgroup
  rw [Nat.card_congr e.toEquiv]
  exact card_subgroups_pGroup_le 3 (Nat.card ι) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod])

/-- A fixed binary sign image pays only for its ternary class components and
a Sylow two-subgroup of the image preimage. -/
theorem card_fixed_tripleSignImage_le_product {b t d : ℕ}
    (B : Subgroup (TripleSignProduct b t)) (hB : IsPGroup 2 B)
    {r : Fin t → Fin d} (hr : IsTripleSignChart B r) :
    Nat.card {H : Subgroup (SymmetricTripleProduct b t) // H.map (tripleSignMap b t) = B} ≤
      (∏ j : Fin d, (Nat.card {i // r i = j} + 1) *
        3 ^ ((Nat.card {i // r i = j} + 1)^2/4)) * 3^t := by
  classical
  let P (K : Subgroup (tripleSignMap b t).ker) : Prop :=
    ∀ (g : B) (v : Fin t → ZMod 3), v ∈ tripleKernelSubmodule b t K →
      (fun i => tripleCoordinateCharacter B i g * v i) ∈ tripleKernelSubmodule b t K
  have hP (H : Subgroup (SymmetricTripleProduct b t)) (hH : H.map (tripleSignMap b t) = B) :
      P (H.subgroupOf (tripleSignMap b t).ker) := by
    subst B
    exact tripleKernelSubmodule_stable H
  let enc (H : {H : Subgroup (SymmetricTripleProduct b t) // H.map (tripleSignMap b t) = B}) :
      {H : Subgroup (SymmetricTripleProduct b t) //
        H.map (tripleSignMap b t) = B ∧ P (H.subgroupOf (tripleSignMap b t).ker)} :=
    ⟨H.val, H.property, hP H.val H.property⟩
  have henc : Function.Injective enc := by
    intro H J h
    apply Subtype.ext
    exact congrArg (fun z : {H : Subgroup (SymmetricTripleProduct b t) //
      H.map (tripleSignMap b t) = B ∧ P (H.subgroupOf (tripleSignMap b t).ker)} => z.val) h
  have hodd : Odd (Nat.card (tripleSignMap b t).ker) := by
    rw [card_tripleSignMap_ker]
    exact (by decide : Odd (3 : ℕ)).pow
  have hfibre := card_fixed_image_subgroups_with_kernel_le_of_odd_ker (tripleSignMap b t)
    (tripleSignMap_surjective b t) hodd B hB P
  rw [card_tripleSignMap_ker] at hfibre
  let φ (K : {K // P K}) : signStableSubspaces (tripleCoordinateCharacter B) :=
    ⟨tripleKernelSubmodule b t K.val, K.property⟩
  have hφ : Function.Injective φ := by
    intro K L h
    exact Subtype.ext (tripleKernelSubmodule_injective b t (congrArg Subtype.val h))
  have hχ (i : Fin t) (g : B) :
      tripleCoordinateCharacter B i g = 1 ∨ tripleCoordinateCharacter B i g = -1 :=
    tripleSignScalar_eq_one_or_neg_one _
  have hchart (i j : Fin t) :
      r i = r j ↔ tripleCoordinateCharacter B i = tripleCoordinateCharacter B j :=
    (hr.2 i j).trans (tripleCoordinateCharacter_eq_iff B i j).symm
  have hcomponents := natCard_signStableSubspaces_le hχ r hchart
  apply (Nat.card_le_card_of_injective enc henc).trans (hfibre.trans ?_)
  apply Nat.mul_le_mul_right (3^t)
  exact (Nat.card_le_card_of_injective φ hφ).trans (hcomponents.trans
    (Finset.prod_le_prod (fun j _ => card_ternary_submodules_le {i // r i = j})))

/-- On the full ternary kernel, the ordinary rank bound is independent of the sign chart. -/
theorem card_fixed_tripleSignImage_le_full {b t : ℕ}
    (B : Subgroup (TripleSignProduct b t)) (hB : IsPGroup 2 B) :
    Nat.card {H : Subgroup (SymmetricTripleProduct b t) // H.map (tripleSignMap b t) = B} ≤
      ((t+1)*3^((t+1)^2/4))*3^t := by
  let P : Subgroup (tripleSignMap b t).ker → Prop := fun _ => True
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd : Odd (Nat.card (tripleSignMap b t).ker) := by
    rw [card_tripleSignMap_ker]
    exact (by decide : Odd (3 : ℕ)).pow
  have h := card_fixed_image_subgroups_with_kernel_le_of_odd_ker (tripleSignMap b t)
    (tripleSignMap_surjective b t) hodd B hB P
  simpa only [P, and_true, Nat.card_subtype_true, card_tripleSignMap_ker] using h.trans
    (Nat.mul_le_mul_right _ (show Nat.card {K // P K} ≤ _ from
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (card_subgroups_pGroup_le 3 t (card_tripleSignMap_ker b t))))

end Erdos1162

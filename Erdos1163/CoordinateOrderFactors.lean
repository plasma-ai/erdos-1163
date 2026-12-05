module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite
public import Erdos1162.SupportFiltration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index

/-!
# Orders of coordinate factors

The prefix filtration of a subdirect subgroup gives an exact product of
coordinate orders. Each factor is normal in the corresponding image.
-/

public section

namespace Erdos1163

open Erdos1162

/-- The order of a subgroup of a finite product is the product of the
coordinate orders in its prefix filtration. -/
theorem card_eq_prod_diagonal {t : ℕ} (F : Fin t → Type)
    [∀ i, Group (F i)] [∀ i, Finite (F i)] (H : Subgroup (∀ i, F i)) :
    Nat.card H = ∏ i, Nat.card (leadingImage H i) := by
  have h := card_supportFiltration H t
  rw [supportFiltration_eq_top_of_le H le_rfl, Subgroup.card_top,
    Finset.filter_true_of_mem (fun i _ => i.isLt)] at h
  exact h

/-- Jointly injective coordinate maps give an exact order factorization by
subgroups normal in their respective coordinate images. -/
theorem exists_coordinate_order_factors {I A Q : Type} [Fintype I] [Group A] [Finite A]
    [Group Q] [Finite Q] (f : I → A →* Q)
    (hf : Function.Injective (fun a : A => fun i => f i a)) :
    ∃ N : I → Subgroup Q,
      (∀ i, N i ≤ (f i).range ∧ ((N i).subgroupOf (f i).range).Normal) ∧
      Nat.card A = ∏ i, Nat.card (N i) := by
  classical
  let e := Fintype.equivFin I
  let P (i : Fin (Fintype.card I)) : Subgroup Q := (f (e.symm i)).range
  let F (i : Fin (Fintype.card I)) : Type := P i
  let φ : A →* ∀ i, F i := MonoidHom.pi (fun i => (f (e.symm i)).rangeRestrict)
  have hφ : Function.Injective φ := by
    intro a b hab
    apply hf
    funext i
    have hi : f (e.symm (e i)) a = f (e.symm (e i)) b :=
      congrArg Subtype.val (congrFun hab (e i))
    simpa only [Equiv.symm_apply_apply] using hi
  let H := φ.range
  have hsurj : IsSubdirect H := by
    intro i x
    obtain ⟨a, rfl⟩ := (f (e.symm i)).rangeRestrict_surjective x
    exact ⟨φ.rangeRestrict a, rfl⟩
  let N (i : Fin (Fintype.card I)) : Subgroup Q := (leadingImage H i).map (P i).subtype
  have hN (i : Fin (Fintype.card I)) (j : I) (hij : e.symm i = j) :
      N i ≤ (f j).range ∧ ((N i).subgroupOf (f j).range).Normal := by
    subst j
    change N i ≤ P i ∧ ((N i).comap (P i).subtype).Normal
    refine ⟨?_, ?_⟩
    · simpa only [N, Subgroup.range_subtype] using
        (leadingImage H i).map_le_range (f := (P i).subtype)
    · dsimp only [N]
      rw [Subgroup.comap_map_eq_self_of_injective (P i).subtype_injective]
      exact hsurj.normal_leadingImage i
  refine ⟨fun i => N (e i), fun i => hN (e i) i (e.symm_apply_apply i), ?_⟩
  calc
    Nat.card A = Nat.card H := Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv
    _ = ∏ i, Nat.card (leadingImage H i) := card_eq_prod_diagonal F H
    _ = ∏ i, Nat.card (N i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      exact Nat.card_congr
        ((leadingImage H i).equivMapOfInjective (P i).subtype (P i).subtype_injective).toEquiv
    _ = ∏ i, Nat.card (N (e i)) := (e.prod_comp (fun i => Nat.card (N i))).symm

end Erdos1163

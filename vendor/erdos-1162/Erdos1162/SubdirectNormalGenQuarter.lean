module

public import Erdos1162.BoundedBinaryOrbitCount
public import Erdos1162.GreedyPeeling
public import Erdos1162.DensityOrder
public import Erdos1162.NormalGenerationNumberBound
public import Erdos1162.ProductReordering
public import Erdos1162.NormalGenerationNumber
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
# Normal generation along subdirect prefixes

The normal generators of the diagonal images bound the number of normal
generators of the full subdirect subgroup.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162.SubdirectNormalGenQuarter


section FiniteOrder

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

private theorem normalGen_prefix_succ (H : SubdirectFamily F) (i : Fin t) :
    normalGenerationNumber (supportFiltration H.val (i.val + 1)) ≤
      normalGenerationNumber (supportFiltration H.val i.val) + normalGenerationNumber (leadingImage H.val i) := by
  let f := coordinateProjection H.val i
  have hker : supportFiltration H.val (i.val + 1) ⊓ f.ker = supportFiltration H.val i.val :=
    supportFiltration_succ_inf_ker H.val i
  apply normalGenerationNumber_le_add_of_le f (H.property i)
    (supportFiltration H.val (i.val + 1)) ?_ le_rfl
  rw [hker]

/-- The original normal-generation budgets of the diagonal images add along
the prefix filtration of a subdirect subgroup. -/
theorem normalGen_top_le_sum_diagonal (H : SubdirectFamily F) :
    normalGenerationNumber (⊤ : Subgroup H.val) ≤ ∑ i, normalGenerationNumber (leadingImage H.val i) := by
  classical
  have hprefix (m : ℕ) (hm : m ≤ t) :
      normalGenerationNumber (supportFiltration H.val m) ≤ ∑ j ∈ Finset.range m,
        if hj : j < t then normalGenerationNumber (leadingImage H.val ⟨j, hj⟩) else 0 := by
    induction m with
    | zero => simp [supportFiltration_zero, normalGenerationNumber_bot]
    | succ m ih =>
      have hmt : m < t := Nat.lt_of_succ_le hm
      rw [Finset.sum_range_succ, dite_eq_left hmt]
      exact (normalGen_prefix_succ F H ⟨m, hmt⟩).trans
        (Nat.add_le_add_right (ih hmt.le) _)
  rw [← supportFiltration_eq_top_of_le H.val le_rfl, Finset.sum_fin_eq_sum_range]
  exact hprefix t le_rfl

private theorem normalGen_top_le_quarter_fin (H : SubdirectFamily F) (weight : Fin t → ℕ)
    (hquarter : ∀ i (N : Subgroup (F i)), N.Normal →
      (normalGenerationNumber N : ℝ) ≤ (weight i : ℝ) / 4) :
    (normalGenerationNumber (⊤ : Subgroup H.val) : ℝ) ≤ (∑ i, (weight i : ℝ)) / 4 := by
  have h := normalGen_top_le_sum_diagonal F H
  calc
    _ ≤ ∑ i, (normalGenerationNumber (leadingImage H.val i) : ℝ) := by exact_mod_cast h
    _ ≤ ∑ i, (weight i : ℝ) / 4 :=
      Finset.sum_le_sum fun i _ =>
        hquarter i _ (IsSubdirect.normal_leadingImage H.property i)
    _ = _ := (Finset.sum_div _ _ _).symm

end FiniteOrder

/-- A quarter bound on every normal subgroup of the actual factors gives
the same bound on normal generation of their full subdirect subgroup. -/
theorem normalGen_top_le_quarter {I : Type} [Fintype I]
    (F : I → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (H : SubdirectFamily F) (weight : I → ℕ)
    (hquarter : ∀ i (N : Subgroup (F i)), N.Normal →
      (normalGenerationNumber N : ℝ) ≤ (weight i : ℝ) / 4) :
    (normalGenerationNumber (⊤ : Subgroup H.val) : ℝ) ≤ (∑ i, (weight i : ℝ)) / 4 := by
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let F' (i : Fin (Fintype.card I)) := F (e i)
  let E : (∀ i, F i) ≃* (∀ i, F' i) := reordering F e
  let H' : SubdirectFamily F' := ⟨H.val.map E.toMonoidHom, by
    intro i y
    obtain ⟨x, hx⟩ := H.property (e i) y
    exact ⟨⟨E x.val, Subgroup.mem_map_of_mem E.toMonoidHom x.property⟩, hx⟩⟩
  let eH : H.val ≃* H'.val := E.subgroupMap H.val
  have hgen := normalGenerationNumber_map_equiv eH (⊤ : Subgroup H.val)
  rw [Subgroup.map_top_of_surjective (eH : H.val →* H'.val) eH.surjective] at hgen
  have h := normalGen_top_le_quarter_fin F' H' (fun i => weight (e i))
    (fun i => hquarter (e i))
  rw [hgen] at h
  have hsum : (∑ i : Fin (Fintype.card I), (weight (e i) : ℝ)) =
      ∑ i : I, (weight i : ℝ) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rwa [hsum] at h

end Erdos1162.SubdirectNormalGenQuarter

module

public import Erdos1162.IsotypicConstituents
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.LinearAlgebra.Projection

/-!
# Generators for the small-multiplicity part of a semisimple module

A power `S^e` of a simple module with `e ≤ t` is spanned by `t` elements, so an isotypic component
of a finite semisimple module with multiplicity at most `t` is spanned by `t` elements
(`exists_span_range_eq_isotypicComponent`). The projection onto an isotypic component along the
others is the action of a ring element (`exists_smul_isotypicComponent_projection`), and hence the
part of multiplicity at most `t` is spanned by `t` elements
(`exists_span_range_eq_smallMultiplicityPart`).
-/

public section

namespace Erdos1162

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A power of a simple module with exponent at most `t` is spanned by `t` elements. -/
theorem exists_span_range_eq_top_pi {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    {e t : ℕ} (het : e ≤ t) : ∃ u : Fin t → Fin e → S, Submodule.span R (Set.range u) = ⊤ := by
  classical
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  refine ⟨fun i => if h : (i : ℕ) < e then Pi.single ⟨i, h⟩ s else 0,
    eq_top_iff.mpr fun y _ => ?_⟩
  rw [← Finset.univ_sum_single y]
  refine sum_mem fun j _ => ?_
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    ((IsSimpleModule.span_singleton_eq_top R hs).ge (Submodule.mem_top : y j ∈ (⊤ : Submodule R S)))
  rw [← ha, Pi.single_smul']
  refine Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨j, j.2.trans_le het⟩, ?_⟩)
  dsimp only
  rw [dite_eq_left j.2]

/-- An isotypic component of a finite semisimple module with multiplicity at most `t` is spanned
by `t` elements. -/
theorem exists_span_range_eq_isotypicComponent [Finite M] [IsSemisimpleModule R M] {t : ℕ}
    {c : isotypicComponents R M} (hc : isotypicMultiplicity c ≤ t) :
    ∃ v : Fin t → M, Submodule.span R (Set.range v) = (c : Submodule R M) := by
  obtain ⟨κ⟩ := nonempty_isotypicConstituents R M
  obtain ⟨u, hu⟩ := exists_span_range_eq_top_pi (R := R) (S := ↥(κ.constituent c)) hc
  have hf : LinearMap.range ((c : Submodule R M).subtype ∘ₗ (κ.linearEquiv c).symm.toLinearMap) =
      (c : Submodule R M) := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  refine ⟨((c : Submodule R M).subtype ∘ₗ (κ.linearEquiv c).symm.toLinearMap) ∘ u, ?_⟩
  rw [Set.range_comp, Submodule.span_image, hu, Submodule.map_top, hf]

/-- In a finite semisimple module, the projection onto an isotypic component along the other
isotypic components is the action of a ring element. -/
theorem exists_smul_isotypicComponent_projection [Finite M] [IsSemisimpleModule R M]
    (c : isotypicComponents R M) :
    ∃ r : R, (∀ x ∈ (c : Submodule R M), r • x = x) ∧
      ∀ c' : isotypicComponents R M, c' ≠ c → ∀ x ∈ (c' : Submodule R M), r • x = 0 := by
  classical
  have := Fintype.ofFinite M
  have hcompl : IsCompl (c : Submodule R M)
      (sSup (isotypicComponents R M \ {(c : Submodule R M)})) := by
    refine ⟨sSupIndep_isotypicComponents R M c.2, codisjoint_iff.mpr ?_⟩
    rw [← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem c.2,
      sSup_isotypicComponents]
  have hcinv : (c : Submodule R M).IsFullyInvariant := .of_mem_isotypicComponents c.2
  have hNinv : (sSup (isotypicComponents R M \ {(c : Submodule R M)})).IsFullyInvariant :=
    isFullyInvariant_iff_sSup_isotypicComponents.mpr ⟨_, Set.sdiff_subset, rfl⟩
  have hcomm (f : Module.End R M) (x : M) :
      Submodule.projection (c : Submodule R M) _ hcompl (f x) =
        f (Submodule.projection (c : Submodule R M) _ hcompl x) := by
    have h : ⊤ ≤ LinearMap.eqLocus (Submodule.projection (c : Submodule R M) _ hcompl ∘ₗ f)
        (f ∘ₗ Submodule.projection (c : Submodule R M) _ hcompl) := by
      rw [← hcompl.sup_eq_top, sup_le_iff]
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply,
          Submodule.projection_apply_of_mem_left hcompl
            (show f y ∈ (c : Submodule R M) from hcinv f hy),
          Submodule.projection_apply_of_mem_left hcompl hy]
      · rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply,
          Submodule.projection_apply_of_mem_right hcompl
            (show f y ∈ sSup (isotypicComponents R M \ {(c : Submodule R M)}) from hNinv f hy),
          Submodule.projection_apply_of_mem_right hcompl hy, map_zero]
    exact LinearMap.mem_eqLocus.mp (h Submodule.mem_top)
  let F : Module.End (Module.End R M) M :=
    { toFun := Submodule.projection (c : Submodule R M) _ hcompl
      map_add' := (Submodule.projection (c : Submodule R M) _ hcompl).map_add
      map_smul' := fun f x => hcomm f x }
  obtain ⟨r, hr⟩ := jacobson_density F Finset.univ
  refine ⟨r, fun x hx => ?_, fun c' hc' x hx => ?_⟩
  · rw [← hr x (Finset.mem_univ x)]
    exact Submodule.projection_apply_of_mem_left hcompl hx
  · rw [← hr x (Finset.mem_univ x)]
    exact Submodule.projection_apply_of_mem_right hcompl (le_sSup (Set.mem_sdiff_of_mem c'.2
      fun h => hc' (Subtype.ext (Set.mem_singleton_iff.mp h))) hx)

variable (R M) in
/-- The part of small multiplicity of a finite semisimple module is spanned by `t` elements of
the module. -/
theorem exists_span_range_eq_smallMultiplicityPart [Finite M] [IsSemisimpleModule R M] (t : ℕ) :
    ∃ v : Fin t → M, Submodule.span R (Set.range v) = smallMultiplicityPart R M t := by
  classical
  have := Fintype.ofFinite (smallMultiplicityComponents R M t)
  choose w hw using fun c : smallMultiplicityComponents R M t =>
    exists_span_range_eq_isotypicComponent (t := t) (c := c.1) c.2
  choose r hr₁ hr₂ using fun c : isotypicComponents R M =>
    exists_smul_isotypicComponent_projection c
  have hmem (c : smallMultiplicityComponents R M t) (i : Fin t) :
      w c i ∈ ((c : isotypicComponents R M) : Submodule R M) := by
    rw [← hw c]
    exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨fun i => ∑ c : smallMultiplicityComponents R M t, w c i, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact sum_mem fun c _ => le_smallMultiplicityPart c.2 (hmem c i)
  · unfold smallMultiplicityPart
    refine iSup₂_le fun c hc => (hw ⟨c, hc⟩).symm.le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have h : r c • ∑ c' : smallMultiplicityComponents R M t, w c' i = w ⟨c, hc⟩ i := by
      rw [Finset.smul_sum, Finset.sum_eq_single ⟨c, hc⟩]
      · exact hr₁ c _ (hmem ⟨c, hc⟩ i)
      · intro c' _ hne
        exact hr₂ c c'.1 (fun h => hne (Subtype.ext h)) _ (hmem c' i)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Erdos1162

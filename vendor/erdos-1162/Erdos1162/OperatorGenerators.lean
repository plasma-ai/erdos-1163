module

public import Erdos1162.RepresentationGeneratorCapacity
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Representations generated under one operator.

Over a principal ideal domain `R`, a submodule of a module spanned by `r` elements is spanned by
`r` elements: map the free module `R^r` onto the module, take the preimage of the submodule, which
is free of rank at most `r`, and push a basis forward.

For a representation `ρ` of `G` on `V` and `g ∈ G`, `V_{ρ(g)}` is `V` as a module over `k[X]`, with
`X` acting as `ρ(g)`. A subrepresentation `W` is a `k[X]`-submodule of `V_{ρ(g)}`. If
`V_{ρ(g)}` is spanned by `r` elements over `k[X]`, then so is `W`, since `k[X]` is a principal
ideal domain. A subrepresentation of `W` containing these elements is stable under `ρ(g)`, hence
a `k[X]`-submodule, so it is all of `W`. Thus `ρ` has uniform generator bound `r`. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Erdos1162

open Polynomial

/-- Over a principal ideal domain, every submodule `N` of a module spanned by `r` elements is
spanned by `r` elements. -/
theorem exists_span_range_eq_of_span_range_eq_top {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] {r : ℕ} {s : Fin r → M}
    (hs : Submodule.span R (Set.range s) = ⊤) (N : Submodule R M) :
    ∃ t : Fin r → M, Submodule.span R (Set.range t) = N := by
  classical
  -- the free module `R^r` maps onto `M`
  let π : (Fin r → R) →ₗ[R] M := Fintype.linearCombination R s
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  -- the preimage of `N` is free, of rank `n ≤ r`
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun R (Fin r)) (N.comap π)
  have hn : n ≤ r := by
    have h := (b.linearIndependent.map' (N.comap π).subtype
      (Submodule.ker_subtype _)).fintype_card_le_finrank
    simpa using h
  -- the images of its basis span `N`; pad them with zeros
  let f : (N.comap π) →ₗ[R] M := π ∘ₗ (N.comap π).subtype
  have hspan : Submodule.span R (Set.range (f ∘ b)) = N := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, LinearMap.range_comp,
      Submodule.range_subtype, Submodule.map_comap_eq_of_surjective hπ]
  refine ⟨Function.extend (Fin.castLE hn) (f ∘ b) 0, le_antisymm ?_ ?_⟩
  · refine (Submodule.span_le.mpr ?_).trans hspan.le
    rintro _ ⟨i, rfl⟩
    by_cases h : ∃ a, Fin.castLE hn a = i
    · obtain ⟨a, rfl⟩ := h
      rw [(Fin.castLE_injective hn).extend_apply]
      exact Submodule.subset_span ⟨a, rfl⟩
    · rw [Function.extend_apply' _ _ _ h]
      exact Submodule.zero_mem _
  · refine hspan.ge.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨Fin.castLE hn a, ?_⟩
    exact (Fin.castLE_injective hn).extend_apply _ _ a

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **One operator.** Let `ρ` be a representation of `G` on `V` and `g ∈ G`. If `V_{ρ(g)}`, the
space `V` as a module over `k[X]` with `X` acting as `ρ(g)`, is spanned by `r` elements over
`k[X]`, then `ρ` has uniform generator bound `r`. -/
theorem SubrepresentationsGeneratedByAtMost.of_aeval_span_eq_top (ρ : Representation k G V)
    (g : G) {r : ℕ} {s : Fin r → Module.AEval' (ρ g)}
    (hs : Submodule.span k[X] (Set.range s) = ⊤) :
    SubrepresentationsGeneratedByAtMost ρ r := by
  intro W
  -- `W` is a `k[X]`-submodule of `V_{ρ(g)}`, spanned by `r` elements `t i`
  have hW : W.toSubmodule ∈ (Algebra.lsmul k k V (ρ g)).invtSubmodule :=
    (Module.End.mem_invtSubmodule _).mpr fun v hv => W.apply_mem_toSubmodule g hv
  obtain ⟨t, ht⟩ := exists_span_range_eq_of_span_range_eq_top hs
    (Module.AEval.mapSubmodule k V (ρ g) ⟨W.toSubmodule, hW⟩)
  have htW (i : Fin r) : (Module.AEval'.of (ρ g)).symm (t i) ∈ W.toSubmodule := by
    have hi : t i ∈ Module.AEval.mapSubmodule k V (ρ g) ⟨W.toSubmodule, hW⟩ :=
      ht ▸ Submodule.subset_span ⟨i, rfl⟩
    exact (Module.AEval.mem_mapSubmodule_apply k V (ρ g)).mp hi
  refine GeneratedByAtMost.iff_forall_subrepresentation.mpr
    ⟨fun i => ⟨_, htW i⟩, fun U hU x => ?_⟩
  -- a subrepresentation `U` of `W` through the `t i` is a `k[X]`-submodule containing them
  let S : Submodule k V := U.toSubmodule.map W.toSubmodule.subtype
  have hS : S ∈ (Algebra.lsmul k k V (ρ g)).invtSubmodule := by
    refine (Module.End.mem_invtSubmodule _).mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨W.toRepresentation g u, U.apply_mem_toSubmodule g hu, rfl⟩
  have hle : Module.AEval.mapSubmodule k V (ρ g) ⟨W.toSubmodule, hW⟩ ≤
      Module.AEval.mapSubmodule k V (ρ g) ⟨S, hS⟩ := by
    rw [← ht, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Module.AEval.mem_mapSubmodule_apply]
    exact ⟨_, hU i, rfl⟩
  have hx : Module.AEval'.of (ρ g) x.1 ∈ Module.AEval.mapSubmodule k V (ρ g) ⟨S, hS⟩ :=
    hle ((Module.AEval.mem_mapSubmodule_apply k V (ρ g)).mpr x.2)
  rw [Module.AEval.mem_mapSubmodule_apply] at hx
  obtain ⟨u, hu, hux⟩ := hx
  rwa [show u = x from Subtype.ext hux] at hu

end Erdos1162

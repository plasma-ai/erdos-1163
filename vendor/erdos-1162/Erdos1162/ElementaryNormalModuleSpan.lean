module

public import Erdos1162.ConjugationRepresentation
public import Erdos1162.MinimalNormalSubgroup
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Normal generation from group algebra spans

If `t` vectors span the conjugation module of an abelian normal subgroup `N` of exponent `p` over
the group algebra `(ℤ/p)[G]`, then `N` is normally generated in `G` by `t` elements
(`normalGen_le_of_elementary_group_algebra_span`).
-/

@[expose] public section

set_option autoImplicit false

open scoped IsMulCommutative MonoidAlgebra

namespace Erdos1162

/-- A generating tuple over the ambient group algebra normally generates
the literal elementary kernel in the ambient group. -/
theorem normalGen_le_of_elementary_group_algebra_span {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] {p : ℕ} [NeZero p]
    (hpow : ∀ x : N, x^p = 1) {t : ℕ} (v : (letI := zmodModule hpow
      Fin t → (conjRepresentation N p).asModule))
    (hgen : letI := zmodModule hpow
      Submodule.span (ZMod p)[G] (Set.range v) = ⊤) : normalGenerationNumber N ≤ t := by
  let := zmodModule hpow
  let ρ := conjRepresentation N p
  let u (i : Fin t) := ρ.asModuleEquiv (v i)
  let W := Submodule.span (ZMod p) (Set.range (fun a : G × Fin t => ρ a.1 (u a.2)))
  have hStable (g : G) {x : Additive N} (hx : x ∈ W) : ρ g x ∈ W := by
    refine Submodule.span_induction (p := fun x _ => ρ g x ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨a,i⟩,rfl⟩
      exact Submodule.subset_span ⟨(g*a,i), by simp only [map_mul,Module.End.mul_apply]⟩
    · rw [map_zero]
      exact W.zero_mem
    · intro a b _ _ ha hb
      simpa only [map_add] using W.add_mem ha hb
    · intro r a _ ha
      simpa only [map_smul] using W.smul_mem r ha
  let S : Subrepresentation ρ := ⟨W,hStable⟩
  have hSpan : Submodule.span (ZMod p)[G] (Set.range v) ≤ S.asSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change u i ∈ W
    exact Submodule.subset_span ⟨(1,i), by simp [ρ]⟩
  have hTop : W = ⊤ := by
    apply top_unique
    intro x _
    have hx : ρ.asModuleEquiv.symm x ∈ S.asSubmodule := hSpan (by rw [hgen]; exact Submodule.mem_top)
    change ρ.asModuleEquiv (ρ.asModuleEquiv.symm x) ∈ W at hx
    simpa only [LinearEquiv.apply_symm_apply] using hx
  exact normalGenerationNumber_le_of_span_eq_top N p u hTop

/-- info: 'Erdos1162.normalGen_le_of_elementary_group_algebra_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_le_of_elementary_group_algebra_span

end Erdos1162

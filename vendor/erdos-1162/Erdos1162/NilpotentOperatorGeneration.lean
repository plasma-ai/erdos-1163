module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Spanning by iterates of a nilpotent operator

`exists_span_nilpotent_iterates` shows that for a nilpotent endomorphism `f` of a finite-dimensional
vector space `V`, there are `dim ker f` vectors `a_i` whose iterates `f^j a_i` span `V`. The proof
takes the `a_i` to be lifts of a basis of the cokernel of `f`.
-/

@[expose] public section

namespace Erdos1162

/-- A finite-dimensional space is spanned by the iterates of lifts of a
basis of the cokernel of a nilpotent operator. The number of lifts equals
the dimension of its kernel. -/
theorem exists_span_nilpotent_iterates {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ a : Fin (Module.finrank K f.ker) → V,
      Submodule.span K (Set.range fun j : ℕ × Fin (Module.finrank K f.ker) =>
        (f ^ j.1) (a j.2)) = ⊤ := by
  classical
  have hdim : Module.finrank K (V ⧸ f.range) = Module.finrank K f.ker := by
    have h₁ := f.range.finrank_quotient_add_finrank
    have h₂ := f.ker.finrank_quotient_add_finrank
    rw [f.quotKerEquivRange.finrank_eq] at h₂
    omega
  let e := finCongr hdim
  let b := Module.finBasis K (V ⧸ f.range)
  choose a ha using fun i : Fin (Module.finrank K f.ker) =>
    f.range.mkQ_surjective (b (e.symm i))
  let W := Submodule.span K (Set.range fun j : ℕ × Fin (Module.finrank K f.ker) =>
    (f ^ j.1) (a j.2))
  have hstable : W ≤ W.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i⟩,rfl⟩
    change f ((f^n) (a i)) ∈ W
    rw [← Module.End.mul_apply, ← pow_succ']
    exact Submodule.subset_span ⟨(n+1,i),rfl⟩
  have hW (i : Fin (Module.finrank K f.ker)) : a i ∈ W := by
    apply Submodule.subset_span
    refine ⟨(0,i),?_⟩
    simp only [pow_zero, Module.End.one_apply]
  have hmap : W.map f.range.mkQ = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨a (e i),hW (e i),?_⟩
    simpa only [e.symm_apply_apply] using ha (e i)
  have hsup : W ⊔ f.range = ⊤ := by
    rw [sup_comm]
    exact (Submodule.map_mkQ_eq_top f.range W).mp hmap
  have hpow (n : ℕ) {v : V} (hv : v ∈ W) : (f^n) v ∈ W := by
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hv
    | succ n ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hstable ih
  have descend (n : ℕ) (hn : ∀ v : V, (f^n) v ∈ W) : ∀ v : V, v ∈ W := by
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hn
    | succ n ih =>
        apply ih
        intro v
        obtain ⟨w,hw,z,hz,hv⟩ := Submodule.mem_sup.mp
          (show v ∈ W ⊔ f.range by rw [hsup]; trivial)
        obtain ⟨u,rfl⟩ := hz
        rw [← hv, map_add]
        apply W.add_mem (hpow n hw)
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hn u
  obtain ⟨n,hn⟩ := hf
  refine ⟨a,?_⟩
  change W = ⊤
  apply top_unique
  intro v _
  exact descend n (fun u => by rw [hn, LinearMap.zero_apply]; exact W.zero_mem) v

end Erdos1162

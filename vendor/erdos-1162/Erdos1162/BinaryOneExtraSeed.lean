module

public import Erdos1162.BinaryPairProducts
import Mathlib.Tactic

/-!
# One extra seed over a product span

If adjoining one vector `z` to a binary subspace `P` gives the whole function space, then every
subspace `L` lies in the sum of `P` and the translate span of a single vector of `L`
(`exists_one_seed_of_span_sup_singleton_eq_top`).
-/

public section

namespace Erdos1162.BinaryPermutationGeneration

/-- If adjoining one vector to a product span gives the whole binary function
space, a containing stable subspace needs at most one further seed. -/
theorem exists_one_seed_of_span_sup_singleton_eq_top {K I : Type} [Group K] [MulAction K I]
    {P L : Submodule (ZMod 2) (I → ZMod 2)} {z : I → ZMod 2}
    (hspan : P ⊔ Submodule.span (ZMod 2) {z} = ⊤) :
    ∃ w : Fin 1 → L, L ≤ Submodule.span (ZMod 2) (Set.range fun p : K × Fin 1 => shift p.1 (w p.2).val) ⊔ P := by
  classical
  by_cases hLP : L ≤ P
  · exact ⟨fun _ => 0,hLP.trans le_sup_right⟩
  have hnot : ¬ (L : Set (I → ZMod 2)) ⊆ P := hLP
  obtain ⟨v,hvL,hvP⟩ := Set.not_subset.mp hnot
  have hcase (x : I → ZMod 2) : x ∈ P ∨ x+z ∈ P := by
    have hx : x ∈ P ⊔ Submodule.span (ZMod 2) {z} := hspan.symm ▸ Submodule.mem_top
    obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hq
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide +kernel) a with rfl | rfl
    · have he' : p=x := by rw [← ha,zero_smul,add_zero] at he; exact he
      exact Or.inl (he' ▸ hp)
    · have he' : p+z=x := by rw [← ha,one_smul] at he; exact he
      right
      rw [← he',add_assoc,show z+z=0 from funext (fun i => (show ∀ a : ZMod 2, a+a=0 by decide +kernel) (z i)),add_zero]
      exact hp
  let w : Fin 1 → L := fun _ => ⟨v,hvL⟩
  let A := Submodule.span (ZMod 2) (Set.range fun p : K × Fin 1 => shift p.1 (w p.2).val)
  have hvA : v ∈ A := by
    apply Submodule.subset_span
    refine ⟨⟨1,0⟩,?_⟩
    funext i
    change v ((1 : K)⁻¹ • i) = v i
    rw [inv_one,one_smul]
  refine ⟨w,fun x _ => ?_⟩
  rcases hcase x with hx | hx
  · exact (le_sup_right : P ≤ A ⊔ P) hx
  · have hz := (hcase v).resolve_left hvP
    have hvx : x+v ∈ P := by
      have hm := P.add_mem hx hz
      convert hm using 1
      funext i
      change x i+v i=(x i+z i)+(v i+z i)
      rw [add_add_add_comm,show z i+z i=0 from (show ∀ a : ZMod 2, a+a=0 by decide +kernel) _,add_zero]
    have hs : (x+v)+v ∈ A ⊔ P := (A ⊔ P).add_mem ((le_sup_right : P ≤ A ⊔ P) hvx) ((le_sup_left : A ≤ A ⊔ P) hvA)
    rwa [add_assoc,show v+v=0 from funext (fun i => (show ∀ a : ZMod 2, a+a=0 by decide +kernel) (v i)),add_zero] at hs

end Erdos1162.BinaryPermutationGeneration

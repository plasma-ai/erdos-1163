module

public import Erdos1162.BinaryPermutationGeneration
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Generators from two invariant sets of coordinates -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.BinaryTwoOrbitGeneration

open BinaryPermutationGeneration

variable {G I A B : Type*} [Group G] [MulAction G I]
  [MulAction G A] [MulAction G B]

/-- Restriction along an embedding of coordinate sets. -/
def restrict {J K : Type*} (e : J ↪ K) : (K → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) e

theorem restrict_shift (e : A ↪ I) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (g : G) (v : I → ZMod 2) :
    restrict e (shift g v) = shift g (restrict e v) := by
  funext a
  change v (g⁻¹ • e a) = v (e (g⁻¹ • a))
  rw [he]

/-- Restriction to an invariant set preserves stability. -/
theorem stable_map (e : A ↪ I) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Stable G (M.map (restrict e)) := by
  intro g v hv
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
  exact Submodule.mem_map.mpr ⟨shift g w,hM g w hw,restrict_shift e he g w⟩

/-- The vectors supported on the remaining coordinates form a stable submodule. -/
theorem stable_inf_ker (e : A ↪ I) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Stable G (M ⊓ LinearMap.ker (restrict e)) := by
  intro g v hv
  refine ⟨hM g v hv.1,LinearMap.mem_ker.mpr ?_⟩
  rw [restrict_shift e he,LinearMap.mem_ker.mp hv.2,map_zero]

theorem restrict_jointly_injective (eA : A ↪ I) (eB : B ↪ I)
    (hcover : ∀ i : I, i ∈ Set.range eA ∨ i ∈ Set.range eB)
    {v w : I → ZMod 2} (hA : restrict eA v = restrict eA w)
    (hB : restrict eB v = restrict eB w) : v = w := by
  funext i
  rcases hcover i with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · exact congrFun hA a
  · exact congrFun hB b

private theorem span_le_map (e : A ↪ I)
    (he : ∀ (g : G) a, e (g • a) = g • e a)
    (S : Submodule (ZMod 2) (I → ZMod 2)) {d : ℕ}
    (u : Fin d → I → ZMod 2) (v : Fin d → A → ZMod 2)
    (hproj : ∀ j, restrict e (u j) = v j) (hS : ∀ (g : G) j, shift g (u j) ∈ S) :
    Submodule.span (ZMod 2) (Set.range fun gi : G × Fin d => shift gi.1 (v gi.2))
      ≤ S.map (restrict e) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨g,j⟩,rfl⟩
  exact Submodule.mem_map.mpr ⟨shift g (u j),hS g j,(restrict_shift e he g (u j)).trans
    (congrArg (shift g) (hproj j))⟩

/-- Lift generators from one coordinate set and from the restricted kernel on
the other coordinate set. The two restrictions together determine every vector. -/
theorem glue (eA : A ↪ I) (eB : B ↪ I)
    (hA : ∀ (g : G) a, eA (g • a) = g • eA a)
    (hB : ∀ (g : G) b, eB (g • b) = g • eB b)
    (hcover : ∀ i : I, i ∈ Set.range eA ∨ i ∈ Set.range eB)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) {a b : ℕ}
    (ha : Generated G (M.map (restrict eA)) a)
    (hb : Generated G ((M ⊓ LinearMap.ker (restrict eA)).map (restrict eB)) b) :
    Generated G M (a+b) := by
  classical
  let K := M ⊓ LinearMap.ker (restrict eA)
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hL (j : Fin a) : ∃ x : M, restrict eA x.val = (u j).val := by
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (u j).property
    exact ⟨⟨x,hx⟩,he⟩
  have hR (j : Fin b) : ∃ x : K, restrict eB x.val = (v j).val := by
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (v j).property
    exact ⟨⟨x,hx⟩,he⟩
  choose left hleft using hL
  choose right hright using hR
  let lifts : Fin (a+b) → M := Fin.addCases left fun j => ⟨(right j).val,(right j).property.1⟩
  let S := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin (a+b) =>
    shift gi.1 (lifts gi.2).val)
  have hSM : S ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g,j⟩,rfl⟩
    exact hM g _ (lifts j).property
  have hsl (g : G) (j : Fin a) : shift g (left j).val ∈ S := by
    have hm : shift g (lifts (Fin.castAdd b j)).val ∈ S :=
      Submodule.subset_span ⟨(g,Fin.castAdd b j),rfl⟩
    simpa only [lifts,Fin.addCases_left] using hm
  have hsr (g : G) (j : Fin b) : shift g (right j).val ∈ S := by
    have hm : shift g (lifts (Fin.natAdd a j)).val ∈ S :=
      Submodule.subset_span ⟨(g,Fin.natAdd a j),rfl⟩
    simpa only [lifts,Fin.addCases_right] using hm
  have hAmap : M.map (restrict eA) ≤ S.map (restrict eA) := by
    exact hu.ge.trans (span_le_map eA hA S (fun j => (left j).val) (fun j => (u j).val) hleft hsl)
  have hBmap : K.map (restrict eB) ≤ (S ⊓ LinearMap.ker (restrict eA)).map (restrict eB) := by
    apply hv.ge.trans
    apply span_le_map eB hB _ (fun j => (right j).val) (fun j => (v j).val) hright
    intro g j
    refine ⟨hsr g j,LinearMap.mem_ker.mpr ?_⟩
    rw [restrict_shift eA hA,LinearMap.mem_ker.mp (right j).property.2,map_zero]
  refine ⟨lifts,le_antisymm hSM ?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Submodule.mem_map.mp (hAmap (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  have hk : x-y ∈ K :=
    ⟨M.sub_mem hx (hSM hy),LinearMap.mem_ker.mpr (by rw [map_sub,hxy,sub_self])⟩
  obtain ⟨z,hz,hzB⟩ := Submodule.mem_map.mp (hBmap (Submodule.mem_map.mpr ⟨x-y,hk,rfl⟩))
  have hzA := (LinearMap.mem_ker.mp hz.2).trans (LinearMap.mem_ker.mp hk.2).symm
  have hzxy := restrict_jointly_injective eA eB hcover hzA hzB
  have hd : x-y ∈ S := hzxy ▸ hz.1
  simpa only [sub_add_cancel] using S.add_mem hd hy

end Erdos1162.BinaryTwoOrbitGeneration

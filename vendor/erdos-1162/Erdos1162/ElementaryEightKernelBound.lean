module

public import Erdos1162.ElementaryEightXorChart
public import Erdos1162.BinaryProperNormalSaving
public import Erdos1162.BinarySmallOrderStructure
import Mathlib.Tactic

/-!
# Three normal generators over an elementary eight-block top

`RegularEightSeedBound` states that every XOR-stable submodule of `BitVec 3 → ℤ/2` is spanned by the
translates of three seeds. For a subgroup `N` normal in the whole group and contained in the pair
kernel, translates of seeds in its flip module give normal generators of `N`
(`CyclicBlockCoordinates.normalGen_le_of_top_module_seeds`), and an XOR chart moves the seed bound
to the actual labels (`generated_of_xor_chart`). Under the seed bound, every such `N` over a
transitive elementary abelian top on eight blocks needs at most three normal generators
(`CyclicBlockCoordinates.normalGen_le_three_of_elementary_eight_top`).
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1162

open BinaryPermutationGeneration

/-- A generator bound on the stable subspaces of the regular binary action on eight labels. -/
def RegularEightSeedBound : Prop :=
  ∀ M : Submodule (ZMod 2) (BitVec 3 → ZMod 2),
    (∀ b (v : BitVec 3 → ZMod 2), v ∈ M → (fun i => v (b ^^^ i)) ∈ M) →
    ∃ a : Fin 3 → M, Submodule.span (ZMod 2)
      (Set.range fun p : BitVec 3 × Fin 3 => fun i => (a p.2).val (p.1 ^^^ i)) = M

variable {X I : Type} {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I)

private theorem normalSpace_stable_under_top (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) :
    Stable F.blockPerm.range (F.normalSpace N hN) := by
  intro t v hv
  obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
  change ∃ k : N, F.displacement (⟨k.val,hN k.property⟩ : F.blockKernel) = v at hv
  obtain ⟨k,rfl⟩ := hv
  let a : F.blockKernel := ⟨k.val,hN k.property⟩
  let b : N := ⟨g*k.val*g⁻¹,(inferInstance : N.Normal).conj_mem _ k.property g⟩
  refine ⟨b,?_⟩
  funext i
  change F.displacement (MulAut.conjNormal g a) i = F.displacement a (((F.blockPerm g)⁻¹) i)
  rw [MulAut.conjNormal_apply]
  exact F.displacement_conj g a.2 i

/-- Translates of seeds in the actual flip module give normal generators
of the original kernel subgroup. -/
theorem CyclicBlockCoordinates.normalGen_le_of_top_module_seeds (N : Subgroup U) [N.Normal]
    (hN : N ≤ F.blockKernel) {d : ℕ} (h : Generated F.blockPerm.range (F.normalSpace N hN) d) : normalGenerationNumber N ≤ d := by
  obtain ⟨a,ha⟩ := h
  have hmem (L : Subgroup U) (hL : L ≤ F.blockKernel) (v : I → ZMod 2) :
      v ∈ F.normalSpace L hL ↔ ∃ k : L, F.displacement (⟨k.val,hL k.property⟩ : F.blockKernel) = v :=
    Iff.rfl
  choose x hx using fun i => (hmem N hN (a i).val).mp (a i).property
  let z : Fin d → U := fun i => (x i).val
  let H := Subgroup.normalClosure (Set.range z)
  have hHN : H ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact (x i).property
  have hHK : H ≤ F.blockKernel := hHN.trans hN
  have hspan : F.normalSpace N hN ≤ F.normalSpace H hHK := by
    apply ha.ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    apply normalSpace_stable_under_top F H hHK g (a i).val
    exact (hmem H hHK _).mpr
      ⟨⟨z i,Subgroup.subset_normalClosure (Set.mem_range_self i)⟩,hx i⟩
  apply Erdos1162.normalGenerationNumber_le (f := z)
  apply le_antisymm hHN
  intro n hn
  let kn : F.blockKernel := ⟨n,hN hn⟩
  have hv : F.displacement kn ∈ F.normalSpace H hHK :=
    hspan ((hmem N hN _).mpr ⟨⟨n,hn⟩,rfl⟩)
  obtain ⟨y,hy⟩ := (hmem H hHK _).mp hv
  have hy' : (⟨y.val,hHK y.property⟩ : F.blockKernel) = kn :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hy)
  have he : y.val = n := congrArg Subtype.val hy'
  exact he ▸ y.property

/-- Translate the checked regular-action seed bound to the actual labels. -/
theorem generated_of_xor_chart {K : Type*} [Group K] [MulAction K I]
    (e : I ≃ BitVec 3) (c : K → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable K M)
    (hRegular : RegularEightSeedBound) : Generated K M 3 := by
  let L : (I → ZMod 2) ≃ₗ[ZMod 2] (BitVec 3 → ZMod 2) :=
    { toFun := fun v i => v (e.symm i)
      invFun := fun w i => w (e i)
      left_inv := fun v => funext fun i => congrArg v (e.symm_apply_apply i)
      right_inv := fun v => funext fun i => congrArg v (e.apply_symm_apply i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W := M.map L.toLinearMap
  have hcompat (g : K) (v : I → ZMod 2) :
      L (shift g v) = fun i => L v (c g⁻¹ ^^^ i) := by
    funext i
    change v (g⁻¹ • e.symm i) = v (e.symm (c g⁻¹ ^^^ i))
    apply congrArg v
    apply e.injective
    rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hW (b : BitVec 3) (v : BitVec 3 → ZMod 2) (hv : v ∈ W) :
      (fun i => v (b ^^^ i)) ∈ W := by
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨g,hg⟩ := hc b
    refine Submodule.mem_map.mpr ⟨shift g⁻¹ u,hM _ _ hu,?_⟩
    change L (shift g⁻¹ u) = fun i => L u (b ^^^ i)
    rw [hcompat,inv_inv,hg]
  obtain ⟨b,hb⟩ := hRegular W hW
  have hseed (i : Fin 3) : ∃ a : M, L a.val = (b i).val := by
    obtain ⟨v,hv,heq⟩ := Submodule.mem_map.mp (b i).property
    exact ⟨⟨v,hv⟩,heq⟩
  choose a ha using hseed
  refine ⟨a,?_⟩
  apply Submodule.map_injective_of_injective (f := L.toLinearMap) L.injective
  change Submodule.map L.toLinearMap
    (Submodule.span (ZMod 2) (Set.range fun p : K × Fin 3 => shift p.1 (a p.2).val)) = W
  rw [Submodule.map_span,← hb]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨⟨g,i⟩,rfl⟩,rfl⟩
    refine ⟨⟨c g⁻¹,i⟩,?_⟩
    change (fun j => (b i).val (c g⁻¹ ^^^ j)) = L (shift g (a i).val)
    rw [hcompat,ha]
  · rintro ⟨⟨w,i⟩,rfl⟩
    obtain ⟨g,hg⟩ := hc w
    refine ⟨shift g⁻¹ (a i).val,⟨⟨g⁻¹,i⟩,rfl⟩,?_⟩
    change L (shift g⁻¹ (a i).val) = fun j => (b i).val (w ^^^ j)
    rw [hcompat,inv_inv,hg,ha]

/-- The checked regular eight-label bound applies to the actual pair kernel. -/
theorem CyclicBlockCoordinates.normalGen_le_three_of_elementary_eight_top
    (hRegular : RegularEightSeedBound) (F : CyclicBlockCoordinates U 2 (Fin 8))
    [IsPretransitive F.blockPerm.range (Fin 8)] (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) : normalGenerationNumber N ≤ 3 := by
  have ht (t : F.blockPerm.range) : t^2 = 1 := by
    obtain ⟨g,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    exact Subtype.ext (hsq g)
  obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) ht
  apply F.normalGen_le_of_top_module_seeds N hN
  exact generated_of_xor_chart e c hc he _ (normalSpace_stable_under_top F N hN) hRegular

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGen_le_three_of_elementary_eight_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CyclicBlockCoordinates.normalGen_le_three_of_elementary_eight_top

end Erdos1162

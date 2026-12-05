module

public import Erdos1162.BinaryPermutationGeneration
public import Erdos1162.CyclicBlockCoordinateExistence
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Pair-sum and pair-constant layers of binary frames

For binary pair coordinates, defines the pair sum (`pairSum`), the pair-constant extension
(`pairConstant`), whose range is the kernel of the pair sum, and the two layers of a module
(`pairSumLayer`, `pairConstantLayer`), both stable under the top when the module is stable.
Generators of the two layers lift to generators of the module (`generated_of_pair_layers`), so a
uniform width `m` for the top action gives width `2 m` for the original action
(`generated_of_top_width`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration

variable {X I : Type*} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- Sum the two values on each original pair. -/
def pairSum : (X → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) where
  toFun f i := f (F.coordinateEquiv (i,0)) + f (F.coordinateEquiv (i,1))
  map_add' f g := by
    funext i
    exact add_add_add_comm _ _ _ _
  map_smul' a f := by
    funext i
    exact (mul_add a (f (F.coordinateEquiv (i,0))) (f (F.coordinateEquiv (i,1)))).symm

/-- Assign the same block value to both points of the original pair. -/
def pairConstant : (I → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun x => (F.coordinateEquiv.symm x).1)

private theorem pairSum_shift (u : U) (v : X → ZMod 2) :
    F.pairSum (shift u v) = shift (F.blockPerm.rangeRestrict u) (F.pairSum v) := by
  funext i
  change v ((u⁻¹ : U).val (F.coordinateEquiv (i,0))) + v ((u⁻¹ : U).val (F.coordinateEquiv (i,1))) =
    v (F.coordinateEquiv ((F.blockPerm u)⁻¹ i,0)) + v (F.coordinateEquiv ((F.blockPerm u)⁻¹ i,1))
  rw [F.apply_coordinateEquiv,F.apply_coordinateEquiv,map_inv]
  rcases (show ∀ a : ZMod 2,a = 0 ∨ a = 1 by decide) (F.displacement u⁻¹ i) with h | h
  · rw [h,zero_add,add_zero]
  · rw [h,zero_add,show (1 : ZMod 2)+1 = 0 by decide,add_comm]

private theorem pairConstant_shift (u : U) (v : I → ZMod 2) :
    F.pairConstant (shift (F.blockPerm.rangeRestrict u) v) = shift u (F.pairConstant v) := by
  funext x
  obtain ⟨⟨i,a⟩,rfl⟩ := F.coordinateEquiv.surjective x
  change v ((F.blockPerm u)⁻¹ (F.coordinateEquiv.symm (F.coordinateEquiv (i,a))).1) =
    v (F.coordinateEquiv.symm ((u⁻¹ : U).val (F.coordinateEquiv (i,a)))).1
  rw [F.coordinateEquiv.symm_apply_apply,F.apply_coordinateEquiv,F.coordinateEquiv.symm_apply_apply,map_inv]

/-- A binary function sums to zero on each pair exactly when it is
constant on each pair. -/
theorem pairSum_ker_eq_range_pairConstant : F.pairSum.ker = F.pairConstant.range := by
  apply SetLike.ext
  intro v
  constructor
  · intro hv
    have hz := LinearMap.mem_ker.mp hv
    refine ⟨fun i => v (F.coordinateEquiv (i,0)),?_⟩
    funext x
    obtain ⟨⟨i,a⟩,rfl⟩ := F.coordinateEquiv.surjective x
    change v (F.coordinateEquiv ((F.coordinateEquiv.symm (F.coordinateEquiv (i,a))).1,0)) = v (F.coordinateEquiv (i,a))
    rw [F.coordinateEquiv.symm_apply_apply]
    rcases (show ∀ b : ZMod 2,b = 0 ∨ b = 1 by decide) a with rfl | rfl
    · rfl
    · exact (show ∀ b c : ZMod 2,b+c = 0 → b=c by decide) _ _ (congrFun hz i)
  · rintro ⟨q,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change q (F.coordinateEquiv.symm (F.coordinateEquiv (i,0))).1 + q (F.coordinateEquiv.symm (F.coordinateEquiv (i,1))).1 = 0
    rw [F.coordinateEquiv.symm_apply_apply,F.coordinateEquiv.symm_apply_apply]
    exact (show ∀ b : ZMod 2,b+b = 0 by decide) _

/-- The image of a stable function space under pair summation. -/
def pairSumLayer (M : Submodule (ZMod 2) (X → ZMod 2)) : Submodule (ZMod 2) (I → ZMod 2) :=
  M.map F.pairSum

/-- The block values whose pair-constant extension lies in the given space. -/
def pairConstantLayer (M : Submodule (ZMod 2) (X → ZMod 2)) : Submodule (ZMod 2) (I → ZMod 2) :=
  M.comap F.pairConstant

theorem pairSumLayer_stable {M : Submodule (ZMod 2) (X → ZMod 2)} (hM : Stable U M) :
    Stable F.blockPerm.range (F.pairSumLayer M) := by
  intro g v hv
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
  exact Submodule.mem_map.mpr ⟨shift u w,hM u w hw,F.pairSum_shift u w⟩

theorem pairConstantLayer_stable {M : Submodule (ZMod 2) (X → ZMod 2)} (hM : Stable U M) :
    Stable F.blockPerm.range (F.pairConstantLayer M) := by
  intro g v hv
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  change F.pairConstant (shift (F.blockPerm.rangeRestrict u) v) ∈ M
  rw [F.pairConstant_shift]
  exact hM u _ hv

/-- Generators for the actual pair sum and its pair-constant kernel lift
to generators for the original stable submodule. -/
theorem generated_of_pair_layers
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) {a b : ℕ}
    (ha : Generated F.blockPerm.range (F.pairSumLayer M) a)
    (hb : Generated F.blockPerm.range (F.pairConstantLayer M) b) :
    Generated U M (a+b) := by
  classical
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hb
  have hlift (i : Fin a) : ∃ x : M,F.pairSum x.val = (v i).val := by
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (v i).property
    exact ⟨⟨x,hx⟩,he⟩
  choose lift hlift using hlift
  let constant (j : Fin b) : M := ⟨F.pairConstant (w j).val,(w j).property⟩
  let seeds : Fin (a+b) → M := Fin.addCases lift constant
  let S := Submodule.span (ZMod 2) (Set.range fun gi : U × Fin (a+b) =>
    shift gi.1 (seeds gi.2).val)
  have hSM : S ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,i⟩,rfl⟩
    exact hM u _ (seeds i).property
  have hleft (u : U) (i : Fin a) : shift u (lift i).val ∈ S := by
    have h : shift u (seeds (Fin.castAdd b i)).val ∈ S :=
      Submodule.subset_span ⟨(u,Fin.castAdd b i),rfl⟩
    simpa only [seeds,Fin.addCases_left] using h
  have hright (u : U) (j : Fin b) : shift u (constant j).val ∈ S := by
    have h : shift u (seeds (Fin.natAdd a j)).val ∈ S :=
      Submodule.subset_span ⟨(u,Fin.natAdd a j),rfl⟩
    simpa only [seeds,Fin.addCases_right] using h
  have hsum : F.pairSumLayer M ≤ S.map F.pairSum := by
    apply hv.ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    refine Submodule.mem_map.mpr ⟨shift u (lift i).val,hleft u i,?_⟩
    rw [F.pairSum_shift,hlift]
  have hconstant : F.pairConstantLayer M ≤ S.comap F.pairConstant := by
    apply hw.ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,j⟩,rfl⟩
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    change F.pairConstant (shift (F.blockPerm.rangeRestrict u) (w j).val) ∈ S
    rw [F.pairConstant_shift]
    exact hright u j
  refine ⟨seeds,le_antisymm hSM ?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp
    (hsum (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  have hk : x-y ∈ F.pairSum.ker := LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  rw [F.pairSum_ker_eq_range_pairConstant] at hk
  obtain ⟨q,hq⟩ := hk
  have hqM : q ∈ F.pairConstantLayer M := by
    change F.pairConstant q ∈ M
    rw [hq]
    exact M.sub_mem hx (hSM hy)
  have hqS : F.pairConstant q ∈ S := hconstant hqM
  rw [hq] at hqS
  simpa only [sub_add_cancel] using S.add_mem hqS hy

/-- A uniform generator bound for the original top action pays once for each
of the two actual pair layers. -/
theorem generated_of_top_width
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) (m : ℕ)
    (hcap : ∀ L : Submodule (ZMod 2) (I → ZMod 2),
      Stable F.blockPerm.range L → Generated F.blockPerm.range L m) :
    Generated U M (2*m) := by
  simpa only [two_mul] using F.generated_of_pair_layers M hM
    (hcap _ (F.pairSumLayer_stable hM)) (hcap _ (F.pairConstantLayer_stable hM))

/-- info: 'Erdos1162.CyclicBlockCoordinates.generated_of_top_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generated_of_top_width

end Erdos1162.CyclicBlockCoordinates

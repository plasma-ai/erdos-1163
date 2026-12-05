module

public import Erdos1162.BinaryEightPairCoordinates
public import Erdos1162.ElementaryEightAugmentationChart
public import Erdos1162.ElementaryEightCarryRows
public import Erdos1162.ElementaryEightThreeOrbitWitnesses

/-!
# Orbit witnesses in the regular full-constant model

Suppose the inner top realizes all translations on the eight labels `BitVec 3`. Let `W` have full
pair-constant layer and pair-sum layer equal, in these labels, to the vectors of vanishing parity
and first moments. Each vector outside `W` has three translates with pairwise sums outside the
augmentation of `W` (`regular_full_constant_three_orbit_witnesses`), and the same conclusion holds
when the pair-sum layer is specified by row `27`
(`regular_full_constant_three_orbit_witnesses_of_row27`).
-/

public section

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ElementaryEightCarry

private theorem zero_inJ3 : inJ3 (0 : Vector) := by
  simp [inJ3,inJ2,inJ,parity,first,second]

private theorem add_inJ3 {v w : Vector} (hv : inJ3 v) (hw : inJ3 w) : inJ3 (v+w) := by
  have hp : parity (v+w) = parity v + parity w := by simp [parity,Finset.sum_add_distrib]
  obtain ⟨⟨hv₀,hv₁⟩,hv₂⟩ := hv
  obtain ⟨⟨hw₀,hw₁⟩,hw₂⟩ := hw
  change parity v = 0 at hv₀
  change parity w = 0 at hw₀
  refine ⟨⟨?_,fun i => ?_⟩,fun i j => ?_⟩
  · change parity (v+w) = 0
    rw [hp,hv₀,hw₀,add_zero]
  · rw [first_add,hv₁,hw₁,add_zero]
  · rw [second_add,hv₂,hw₂,add_zero]

private theorem smul_inJ3 (a : ZMod 2) {v : Vector} (hv : inJ3 v) : inJ3 (a • v) := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide +kernel) a with rfl | rfl
  · simpa only [zero_smul] using zero_inJ3
  · simpa only [one_smul] using hv

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

private theorem labeled_pairSum_shift (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (he : ∀ g x, e (g • x) = c g ^^^ e x) (t : T) (v : I → ZMod 2) :
    elementaryEightLabelMap e (E.pairSum (shift t v)) =
      fun x => elementaryEightLabelMap e (E.pairSum v) (c (E.blockPerm.rangeRestrict t⁻¹) ^^^ x) := by
  funext x
  let j := e.symm x
  have h := congrFun (E.pairCoordinates_shift t (E.blockPerm t⁻¹) (E.displacement t⁻¹) rfl rfl v)
    (Fin.natAdd 8 j)
  rw [E.pairCoordinates_right] at h
  change _ = Fin.append
    (fun k => E.pairCoordinates v (Fin.castAdd 8 (E.blockPerm t⁻¹ k)) +
      E.displacement t⁻¹ k * E.pairCoordinates v (Fin.natAdd 8 (E.blockPerm t⁻¹ k)))
    (fun k => E.pairCoordinates v (Fin.natAdd 8 (E.blockPerm t⁻¹ k))) (Fin.natAdd 8 j) at h
  rw [Fin.append_right,E.pairCoordinates_right] at h
  change E.pairSum (shift t v) j = E.pairSum v (e.symm (c (E.blockPerm.rangeRestrict t⁻¹) ^^^ x))
  rw [h]
  apply congrArg (E.pairSum v)
  apply e.injective
  change e (E.blockPerm.rangeRestrict t⁻¹ • j) = e (e.symm (c (E.blockPerm.rangeRestrict t⁻¹) ^^^ x))
  simp only [he,j,Equiv.apply_symm_apply]

/-- For the full-constant regular model with pair-sum layer J², each outside
vector has three original translates separated modulo the actual augmentation. -/
theorem regular_full_constant_three_orbit_witnesses
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g x, e (g • x) = c g ^^^ e x)
    (W : Submodule (ZMod 2) (I → ZMod 2)) (hconst : E.pairConstantLayer W = ⊤)
    (hsum : ∀ m, m ∈ E.pairSumLayer W ↔ inJ2 (elementaryEightLabelMap e m))
    (v : I → ZMod 2) (hv : v ∉ W) :
    ∃ g : Fin 3 → T, ∀ i j, i ≠ j → shift (g i) v + shift (g j) v ∉ binaryAugmentation T W := by
  let P := (elementaryEightLabelMap e).toLinearMap.comp E.pairSum
  have hW (x : I → ZMod 2) : x ∈ W ↔ inJ2 (P x) := by
    constructor
    · intro hx
      exact (hsum _).mp (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
    · intro hx
      obtain ⟨y,hy,heq⟩ := Submodule.mem_map.mp ((hsum (E.pairSum x)).mpr hx)
      have hd : x-y ∈ E.pairSum.ker := LinearMap.mem_ker.mpr (by rw [map_sub,heq,sub_self])
      rw [E.pairSum_ker_eq_range_pairConstant] at hd
      obtain ⟨b,hb⟩ := hd
      have hbW : E.pairConstant b ∈ W := by
        change b ∈ E.pairConstantLayer W
        rw [hconst]
        trivial
      have hxy : x-y+y ∈ W := W.add_mem (hb ▸ hbW) hy
      rwa [sub_add_cancel] at hxy
  have hShift (t : T) (x : I → ZMod 2) :
      P (shift t x) = fun y => P x (c (E.blockPerm.rangeRestrict t⁻¹) ^^^ y) :=
    E.labeled_pairSum_shift e c he t x
  have hAug {x : I → ZMod 2} (hx : x ∈ binaryAugmentation T W) : inJ3 (P x) := by
    change x ∈ Submodule.span (ZMod 2) (Set.range fun p : T × W => shift p.1 p.2.val + p.2.val) at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨t,w⟩,rfl⟩ := hz
      change inJ3 (P (shift t w.val + w.val))
      rw [map_add,hShift]
      exact delta_inJ3_of_inJ2 (c (E.blockPerm.rangeRestrict t⁻¹)) ((hW _).mp w.property)
    | zero =>
      rw [map_zero]
      exact zero_inJ3
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_inJ3 hx hy
    | smul a x _ hx =>
      rw [map_smul]
      exact smul_inJ3 a hx
  obtain ⟨s,hs⟩ := exists_three_xor_translates_outside_J3 (P v) (fun h => hv ((hW v).mpr h))
  choose t ht using fun i => hc (s i)
  choose g hg using fun i => E.blockPerm.rangeRestrict_surjective (t i)
  refine ⟨fun i => (g i)⁻¹,fun i j hij h => ?_⟩
  have hh := hAug h
  apply hs i j hij
  simp only [map_add,hShift,inv_inv,hg,ht] at hh
  exact hh

open ElementaryEightModule in
/-- The literal regular full-constant state has the row-27 pair-sum layer. -/
theorem regular_full_constant_three_orbit_witnesses_of_row27
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g x, e (g • x) = c g ^^^ e x)
    (W : Submodule (ZMod 2) (I → ZMod 2)) (hconst : E.pairConstantLayer W = ⊤)
    (hrow : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.pairSumLayer W).map (elementaryEightLabelMap e).toLinearMap)
    (v : I → ZMod 2) (hv : v ∉ W) :
    ∃ g : Fin 3 → T, ∀ i j, i ≠ j → shift (g i) v + shift (g j) v ∉ binaryAugmentation T W := by
  let L := elementaryEightLabelMap e
  let B := (E.pairSumLayer W).map L.toLinearMap
  refine E.regular_full_constant_three_orbit_witnesses e c hc he W hconst ?_ v hv
  intro m
  have hm := row27_mem_iff_inJ2 B hrow (L m)
  constructor
  · intro h
    exact hm.mp (Submodule.mem_map.mpr ⟨m,h,rfl⟩)
  · intro h
    obtain ⟨x,hx,heq⟩ := Submodule.mem_map.mp (hm.mpr h)
    exact L.injective heq ▸ hx

/-- info: 'Erdos1162.CyclicBlockCoordinates.regular_full_constant_three_orbit_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_full_constant_three_orbit_witnesses

/-- info: 'Erdos1162.CyclicBlockCoordinates.regular_full_constant_three_orbit_witnesses_of_row27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_full_constant_three_orbit_witnesses_of_row27

end Erdos1162.CyclicBlockCoordinates

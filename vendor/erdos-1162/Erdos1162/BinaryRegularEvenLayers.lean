module

public import Erdos1162.BinaryRegularLargeLayers
public import Erdos1162.BinaryRegular45TinyLayers

/-!
# Even spaces from regular row 45

In an XOR chart, regular row `45` describes exactly the even-sum subspace on eight labels
(`regularRow45_eq_evenSpace`). For inner coordinates on eight pairs, if the pair-constant layer is
the whole block space and the pair-sum layer equals the entire even-sum subspace on the blocks, then
the original subspace equals the even-sum subspace on all sixteen points
(`eq_evenSpace_of_full_pair_layers`).
-/

public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162.CyclicBlockCoordinates

open Equiv ElementaryEightModule
open BinaryRegularOuterLayers (naturalXorLabel parity_row)

/-- Row 45 describes the even coordinate sum on the original eight labels. -/
theorem regularRow45_eq_evenSpace (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (e : Fin 8 ≃ BitVec 3) (hrow : RegularLayerRow e M 45) : M = evenSpace (Fin 8) := by
  let L := elementaryEightLabelMap e
  ext v
  rw [mem_evenSpace]
  let w := encode (L v)
  have hsum : ∑ i : Fin 8, L v (naturalXorLabel i) = ∑ i, v i :=
    Fintype.sum_equiv (naturalXorLabel.trans e.symm) _ _ (fun _ => rfl)
  have hc := parity_row w
  rw [hrow w, show decode w = L v from decode_encode _, hsum] at hc
  refine Iff.trans ?_ hc
  constructor
  · exact Submodule.mem_map_of_mem
  · intro hv
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hv
    exact L.injective he ▸ hu

/-- When the pair constants are full, even pair sums determine the even space on all points. -/
theorem eq_evenSpace_of_full_pair_layers {I : Type} [Fintype I] {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (W : Submodule (ZMod 2) (I → ZMod 2))
    (hL : E.pairConstantLayer W = ⊤) (hS : E.pairSumLayer W = evenSpace (Fin 8)) :
    W = evenSpace I := by
  apply le_antisymm
  · intro v hv
    rw [mem_evenSpace, ← E.sum_pairSum]
    apply (mem_evenSpace _).mp
    rw [← hS]
    exact Submodule.mem_map_of_mem hv
  · intro v hv
    have hs : E.pairSum v ∈ E.pairSumLayer W := by
      rw [hS, mem_evenSpace, E.sum_pairSum]
      exact (mem_evenSpace v).mp hv
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hs
    have hd : v - u ∈ E.pairSum.ker := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    rw [E.pairSum_ker_eq_range_pairConstant] at hd
    obtain ⟨a,ha⟩ := hd
    have hmem : a ∈ E.pairConstantLayer W := by
      rw [hL]
      exact Submodule.mem_top
    have hvsub : v - u ∈ W := ha ▸ hmem
    simpa only [sub_add_cancel] using W.add_mem hvsub hu

/-- info: 'Erdos1162.CyclicBlockCoordinates.regularRow45_eq_evenSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regularRow45_eq_evenSpace

/-- info: 'Erdos1162.CyclicBlockCoordinates.eq_evenSpace_of_full_pair_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_evenSpace_of_full_pair_layers

end Erdos1162.CyclicBlockCoordinates

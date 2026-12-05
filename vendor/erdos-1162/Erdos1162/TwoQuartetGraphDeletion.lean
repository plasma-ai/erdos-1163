module

public import Erdos1162.EightAdditiveDeletion
public import Erdos1162.TwoQuartetGraphComparison

/-!
# Forward row for graph-kernel two-quartet orbits

For some `K ≥ 0` and all sufficiently large `n` of either parity, `graph_two_quartet_forward_row`
bounds the family ratio of subgroups of `S_n` with a marked graph-kernel two-quartet orbit by
`K 2^(-n/256) / n` times the sum of the total ratios in degrees below `n`.
-/

public section

set_option autoImplicit false

open Equiv Filter

namespace Erdos1162

/-- All graph-kernel two-quartet orbits satisfy the strict forward row in
both ambient parities. -/
theorem graph_two_quartet_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasGraphTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply eight_point_additive_recurrence HasGraphTwoQuartetLocalAction
  intro U hU
  obtain ⟨ht,x,B,hB,hsize,hblocks,hthree,hfaith⟩ := hU
  let := ht
  obtain ⟨f,hf⟩ := two_quartet_graph_has_faithful_six_label_action U hB hsize hblocks hfaith hthree
  refine ⟨f.range,0,1,le_rfl,zero_le_one,fun b J => ?_⟩
  rw [zero_mul,zero_add,one_mul]
  exact_mod_cast (orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)).le

/-- info: 'Erdos1162.graph_two_quartet_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graph_two_quartet_forward_row

end Erdos1162

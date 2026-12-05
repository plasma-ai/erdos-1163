module

public import Erdos1162.BinaryIndexTwoAbelianization
public import Erdos1162.RelativeBurnsideExact
public import Mathlib.GroupTheory.Rank

/-!
# Ambient rank from an index-two normal subgroup

For a normal subgroup `N` of index two and an element `u ∉ N` whose square lies in the relative
Burnside denominator of `N`, the relative denominator of the whole group equals that of `N`
(`relativeBurnsideDenominator_top_eq_of_index_two`). For a finite 2-group this gives
`normalGenerationNumber N + 1 ≤ Group.rank G` (`normalGen_succ_le_rank_of_index_two`).
-/

public section

open scoped commutatorElement

namespace Erdos1162

/-- An outside element whose square is a relative defect makes the relative
Frattini denominator of an index-two subgroup equal to the ambient one. -/
theorem relativeBurnsideDenominator_top_eq_of_index_two {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hidx : N.index = 2) {u : G} (hu : u ∉ N)
    (hsq : u^2 ∈ relativeBurnsideDenominator N) :
    relativeBurnsideDenominator (⊤ : Subgroup G) = relativeBurnsideDenominator N := by
  let D := relativeBurnsideDenominator N
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
  have hc : commutator G ≤ D := commutator_le_relativeBurnside_of_index_two N hidx
  let : IsMulCommutative (G ⧸ D) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hc
  let q : G →* G ⧸ D := QuotientGroup.mk' D
  have hq_sq (g : G) (hg : g^2 ∈ D) : q g ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (g^2)).mpr hg
  have hN_sq (g : G) (hg : g ∈ N) : q g ^ 2 = 1 :=
    hq_sq g (Subgroup.subset_normalClosure (Or.inr ⟨⟨g,hg⟩,rfl⟩))
  have hG_sq (g : G) : g^2 ∈ D := by
    apply (QuotientGroup.eq_one_iff (N := D) (g^2)).mp
    change q (g^2) = 1
    rw [map_pow]
    by_cases hg : g ∈ N
    · exact hN_sq g hg
    have hv : u⁻¹ * g ∈ N := (Subgroup.mul_mem_iff_of_index_two hidx).mpr (by
      simp only [Subgroup.inv_mem_iff,hu,hg])
    have hcomm : Commute (q u) (q (u⁻¹*g)) := mul_comm' _ _
    calc
      q g ^ 2 = (q u * q (u⁻¹*g)) ^ 2 := by rw [← map_mul,mul_inv_cancel_left]
      _ = q u ^ 2 * q (u⁻¹*g) ^ 2 := hcomm.mul_pow 2
      _ = 1 := by rw [hq_sq u hsq,hN_sq _ hv,mul_one]
  apply le_antisymm _ (relativeBurnsideDenominator_mono le_top)
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨g,n⟩,rfl⟩ | ⟨n,rfl⟩)
  · exact hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) n.property)
  · exact hG_sq n.val

/-- If one outside lift has square in the relative Frattini denominator, the
ambient generating rank needs one more generator than the relative subgroup. -/
theorem normalGen_succ_le_rank_of_index_two {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] (hidx : N.index = 2)
    {u : G} (hu : u ∉ N) (hsq : u^2 ∈ relativeBurnsideDenominator N) :
    normalGenerationNumber N + 1 ≤ Group.rank G := by
  have hD := relativeBurnsideDenominator_top_eq_of_index_two N hidx hu hsq
  have hpow : 2^(normalGenerationNumber N + 1) = 2^normalGenerationNumber (⊤ : Subgroup G) := by
    rw [pow_succ,← relativeBurnside_relIndex_eq_pow_normalGen hG N,
      ← relativeBurnside_relIndex_eq_pow_normalGen hG (⊤ : Subgroup G),hD,Subgroup.relIndex_top_right]
    simpa only [hidx] using (relativeBurnsideDenominator N).relIndex_mul_index
      (relativeBurnsideDenominator_le N)
  have hgen := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow
  rw [hgen]
  obtain ⟨s,hcard,hspan⟩ := Group.rank_spec G
  have hn : Subgroup.normalClosure (s : Set G) = ⊤ :=
    top_unique (hspan ▸ Subgroup.closure_le_normalClosure)
  exact (normalGenerationNumber_le_card hn).trans_eq hcard

/-- info: 'Erdos1162.relativeBurnsideDenominator_top_eq_of_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relativeBurnsideDenominator_top_eq_of_index_two

/-- info: 'Erdos1162.normalGen_succ_le_rank_of_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_succ_le_rank_of_index_two

end Erdos1162

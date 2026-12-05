module

public import Erdos1162.BinaryExtraspecialNormalFUnitCheck

/-!
# Unit-cost axis envelopes for actual extraspecial kernels

For stable subspaces `A ≤ K` of the extraspecial eight-point permutation module, `unitAxisEnvelope`
singles out the full `K` with `A` zero or constant. In every other case there exist `d,z` with
`|K| ≤ |A| 2^d`, `d+z ≤ 8` and `z ≤ 4`, such that the product of the fixed-axis and central-top-axis
counts is at most `|A| 2^z`. A second bound using the full top axis or `4|K|` applies to every pair,
including the exceptional pairs.
-/

public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

/-- Unit-cost axis bounds for an actual extraspecial kernel and denominator.
Only the zero and constant denominators in the full kernel need a proper subgroup. -/
theorem unitAxisEnvelope {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hK : Stable finBlock K) (hA : Stable finBlock A) (hAK : A ≤ K) :
    ((K = ⊤ ∧ ∃ a : Fin 15, (a = 0 ∨ a = 1) ∧
      ∀ v : BitVec 8, vector v ∈ A ↔ inMask (moduleMask a) v = true) ∨
      ∃ d z : ℕ, Nat.card K ≤ Nat.card A * 2^d ∧
        Nat.card {v // fixedAxis K A v} * Nat.card {g // centralTopAxis K A g} ≤
          Nat.card A * 2^z ∧ d + z ≤ 8 ∧ z ≤ 4) ∧
    (∃ d z : ℕ, Nat.card K ≤ 2 * Nat.card A * 2^d ∧
      (Nat.card {v // fixedAxis K A v} * Nat.card {g // topAxis K A g} ≤
          2 * Nat.card A * 2^z ∨ 4 * Nat.card K ≤ Nat.card A * 2^z) ∧
      d + z ≤ 8 ∧ z ≤ 4) := by
  obtain ⟨k,hk⟩ := exists_moduleMask K hK
  obtain ⟨a,ha⟩ := exists_moduleMask A hA
  have hks : Nat.card K = axisCodeCount k := card_of_codedSpan K (moduleBasis k)
    (axis_codedSpan_nodup k).1 (fun v => (hk v).trans (inMask_span _ _))
  have has : Nat.card A = axisCodeCount a := card_of_codedSpan A (moduleBasis a)
    (axis_codedSpan_nodup a).1 (fun v => (ha v).trans (inMask_span _ _))
  obtain ⟨hker,hnonker⟩ := unitAxisCheck k a (mask_join_of_subspace_le ha hk hAK)
  constructor
  · rcases hker with ⟨rfl,hsmall⟩ | ⟨hd,hz,hcost,hz4⟩
    · left
      refine ⟨?_,a,hsmall,ha⟩
      apply top_unique
      intro v _
      obtain ⟨w,rfl⟩ := vector_surjective v
      exact (hk w).mpr (fullMask_fourteen w)
    · right
      rw [hks,has]
      exact ⟨_,_,hd,(Nat.mul_le_mul (fixed_axis_le hk ha) (central_axis_le hk ha)).trans hz,
        hcost,hz4⟩
  · obtain ⟨hd,hz,hcost,hz4⟩ := hnonker
    rw [hks,has]
    refine ⟨_,_,hd,?_,hcost,hz4⟩
    rcases hz with hc | hc
    · exact Or.inl ((Nat.mul_le_mul (fixed_axis_le hk ha) (top_axis_le hk ha)).trans hc)
    · exact Or.inr hc

end Erdos1162.ExtraspecialBinaryModule

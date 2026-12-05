module

public import Erdos1162.MixedPrimitiveBlockBounds
public import Erdos1162.NaturalAlternatingBlockComparison
public import Erdos1162.SparseBlockOrderRank

/-!
# Half-width comparison for mixed block tops

Under `MixedBlockRankIncrement q`, `mixed_block_top_sublinear_rank_of_increment` transfers sublinear
generator rank from `P` to `MixedBlockTop q P`. `BoundedFibreWreathComparison` requires that for
each block-size bound there is an `M > 0` such that, for all large widths `w`, transitive groups `U`
with a minimal block within the bound and `M·rank U ≤ w` admit a half-width comparison at cost
`2^{⌊w(b+w)/1024⌋}` for every exterior degree `b`. Assuming this comparison,
`BlockOrderLogSublinear q`, the rank increment and sublinear rank for `P`,
`mixed_block_comparison_of_bounded_fibres` gives `LargeTransitiveComparisonFor (MixedBlockTop q P)`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped Pointwise

namespace Erdos1162

/-- The rank estimate for a full tower also applies to a single layer
above a family with sublinear generator rank. -/
theorem mixed_block_top_sublinear_rank_of_increment {q : ℕ → ℕ}
    {P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (hlocal : MixedBlockRankIncrement q) (hP : TransitiveFamilySublinearRank P) :
    TransitiveFamilySublinearRank (MixedBlockTop q P) := by
  intro ε hε
  filter_upwards [deep_mixed_block_sublinear_rank hlocal hP ε hε] with w hw
  intro U ht hU
  obtain ⟨ht',x,D,hD,hBudget,hTop⟩ := hU
  exact hw U ht (deep_mixed_block_tower_iff.mpr (Or.inr
    ⟨ht',x,D,hD,hBudget,deep_mixed_block_tower_iff.mpr (Or.inl hTop)⟩))

/-- For bounded fibre degree a sufficiently small rank of the entire
source must give a uniform comparison through the actual block action. -/
@[expose] def BoundedFibreWreathComparison : Prop :=
  ∀ R : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ᶠ w : ℕ in atTop,
    ∀ (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
      {x : Fin w} {D : Set (Fin w)} (_hD : IsMinimalBlock U x D),
      Nat.card D ≤ R → M*Group.rank U ≤ w →
      ∃ L : Subgroup (Perm (Fin (w/2))), ∀ b (J : Subgroup (Perm (Fin b))),
        Nat.card (OrbitQuotientMap J U) ≤ 2^(w*(b+w)/1024)*Nat.card (OrbitQuotientMap J L)

/-- The unbounded sparse component and the natural alternating component
supply half-width comparisons. The bounded fibres use the small-rank
wreath comparison. -/
theorem mixed_block_comparison_of_bounded_fibres {q : ℕ → ℕ}
    {P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop} (hq : BlockOrderLogSublinear q)
    (hlocal : MixedBlockRankIncrement q) (hP : TransitiveFamilySublinearRank P)
    (hBounded : BoundedFibreWreathComparison) : LargeTransitiveComparisonFor (MixedBlockTop q P) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hq (1/4096) (by norm_num))
  obtain ⟨M,hM,hMcomp⟩ := hBounded R
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hrank := mixed_block_top_sublinear_rank_of_increment hlocal hP
  filter_upwards [hMcomp,hrank (1/(M:ℝ)) (by positivity),hrank 1 (by norm_num),
    natural_alternating_block_comparison] with w hb hr h1 hn
  intro b U ht hU
  have hsmallRank : M*Group.rank U ≤ w := by
    have h := hr U ht hU
    rw [one_div_mul_eq_div] at h
    have h' := (le_div_iff₀ hM').mp h
    exact_mod_cast (by simpa only [mul_comm] using h' : (M:ℝ)*Group.rank U ≤ w)
  have hRank : Group.rank U ≤ w := by
    have h := h1 U ht hU
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨ht',x,D,hD,hBudget,_⟩ := hU
  let := ht'
  rcases hBudget with hsp | ⟨hdeg,hAlt⟩
  · by_cases hl : Nat.card D ≤ R
    · obtain ⟨L,hL⟩ := hb U hD hl hsmallRank
      exact ⟨L,hL b⟩
    · let r := Nat.card D
      have hq' := hR r (by dsimp [r] at *; omega)
      have hq'' : (q r:ℝ) ≤ (1/4096:ℝ)*r := by
        apply le_trans _ hq'
        exact le_mul_of_one_le_right (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)])
      have hqNat : q r≤r/4096 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr
        have h : (q r:ℝ)*4096 ≤ r := by linarith
        exact_mod_cast h
      have hSmall : Nat.card (inducedGroup (stabilizer U D) D) ≤ 2^(r/4096) := by
        rw [← card_numberedGroup (G := inducedGroup (stabilizer U D) D) (e := Finite.equivFin D)]
        exact hsp.trans (Nat.pow_le_pow_right (by decide) hqNat)
      let f := MulAction.toPermHom U (blockSystem U D)
      have hTop : Group.rank f.range ≤ w :=
        (Group.rank_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans hRank
      obtain ⟨L,hL⟩ := original_minimal_block_half_degree_order_comparison U hD hSmall hTop
      exact ⟨L,hL b⟩
  · exact hn b U ht ⟨ht',x,D,hD,hdeg,hAlt⟩

end Erdos1162

/-- info: 'Erdos1162.mixed_block_comparison_of_bounded_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.mixed_block_comparison_of_bounded_fibres

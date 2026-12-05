module

public import Erdos1162.CommutatorNormalGeneration
public import Erdos1162.TransitiveGeneration
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# Middle binomial and logarithmic normal generator bounds

The middle binomial coefficient at `k+1` is at most twice that at `k` for every natural `k`, and
`k.choose (k/2) + k` is at most `2^(k-1)` for `k ≥ 5` and `2^(k-1) + 2` for `k ≥ 3`. A nonempty
finite transitive 2-group action has power-of-two degree, and a proper normal subgroup of a group of
order `2^k` needs at most `k-1` normal generators for `k > 0`. An elementary abelian transitive pair
top on `2^k` blocks gives at most `k` normal generators for every normal image.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

/-- The middle binomial coefficient at `k + 1` is at most twice the one at `k`. -/
theorem choose_middle_succ_le_two_mul (k : ℕ) :
    (k+1).choose ((k+1)/2) ≤ 2 * k.choose (k/2) := by
  have hpos := Nat.choose_pos (Nat.div_le_self k 2)
  rcases Nat.eq_zero_or_pos ((k+1)/2) with h | h
  · rw [h, Nat.choose_zero_right]
    omega
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hr, Nat.choose_succ_succ', two_mul]
    exact Nat.add_le_add (Nat.choose_le_middle r k) (Nat.choose_le_middle (r+1) k)

/-- From `k = 5` on, the middle binomial coefficient plus `k` is at most `2^(k-1)`. -/
theorem choose_middle_add_le_two_pow_pred {k : ℕ} (hk : 5 ≤ k) :
    k.choose (k/2) + k ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hs := choose_middle_succ_le_two_mul k
    have hp : 2^(k+1-1) = 2 * 2^(k-1) := by
      rw [Nat.add_sub_cancel, ← pow_succ', Nat.sub_add_cancel (by omega)]
    omega

/-- From `k = 3` on, the middle binomial coefficient plus `k` is at most `2^(k-1) + 2`. -/
theorem choose_middle_add_le_two_pow_pred_add_two {k : ℕ} (hk : 3 ≤ k) :
    k.choose (k/2) + k ≤ 2^(k-1) + 2 := by
  rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | h
  · decide
  · decide
  · exact (choose_middle_add_le_two_pow_pred h).trans (Nat.le_add_right _ 2)

/-- The actual degree of a nonempty transitive binary action is a power of two. -/
theorem binary_transitive_card_eq_two_pow {G X : Type} [Group G] [Finite G]
    [Finite X] [Nonempty X] [MulAction G X] [IsPretransitive G X] (hG : IsPGroup 2 G) :
    ∃ k : ℕ, Nat.card X = 2^k := by
  let x : X := Classical.choice inferInstance
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  have hd := (stabilizer G x).index_dvd_card
  rw [index_stabilizer_of_transitive G x, hn] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨k, hk⟩

/-- Ordinary generators of a normal subgroup also normally generate it in
the ambient group. -/
theorem normalGen_le_subgroup_rank {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    [Finite N] : normalGenerationNumber N ≤ Group.rank N := by
  obtain ⟨s, hcard, hgen⟩ := Group.rank_spec N
  let e : N ↪ G := ⟨N.subtype, N.subtype_injective⟩
  let t := s.map e
  have hclosure : Subgroup.normalClosure (t : Set G) = N := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.property
    · have htop : (⊤ : Subgroup N) ≤
          (Subgroup.normalClosure (t : Set G)).comap N.subtype := by
        rw [← hgen, Subgroup.closure_le]
        intro x hx
        exact Subgroup.subset_normalClosure (Finset.mem_map_of_mem e hx)
      intro x hx
      exact htop (Subgroup.mem_top (x := ⟨x, hx⟩))
  exact (normalGenerationNumber_le_card hclosure).trans_eq ((Finset.card_map e).trans hcard)

/-- A proper normal subgroup of a group of order `2^k` has at most `k-1`
ambient normal generators. -/
theorem normalGen_proper_le_log_of_card {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) {k : ℕ} (hk : 0 < k)
    (hcard : Nat.card G = 2^k) : normalGenerationNumber N ≤ k-1 := by
  have hindex : 2 ≤ N.index := N.one_lt_index_of_ne_top hproper
  have hpow : 2^(k-1) * 2 = 2^k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hsize : Nat.card N ≤ 2^(k-1) := by
    have hmul := (Nat.mul_le_mul_left (Nat.card N) hindex).trans_eq N.card_mul_index
    rw [hcard, ← hpow] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (by decide)
  exact (normalGen_le_subgroup_rank N).trans ((rank_le_natLog_card N).trans
    ((Nat.log_mono_right hsize).trans_eq (Nat.log_pow one_lt_two (k-1))))

/-- The transitive elementary abelian top acts regularly on the actual blocks. -/
theorem CyclicBlockCoordinates.card_top_range_of_elementary
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (i : I) (hpow : ∀ u : U, (F.blockPerm u)^2 = 1) : Nat.card F.blockPerm.range = Nat.card I := by
  have horder (a : F.blockPerm.range) : orderOf a ∣ 2 := by
    obtain ⟨u, hu⟩ := a.property
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    change (a : Perm I)^2 = 1
    rw [← hu]
    exact hpow u
  let : SMulCommClass F.blockPerm.range F.blockPerm.range I :=
    ⟨fun a b j => by rw [← mul_smul, ← mul_smul, (Commute.of_orderOf_dvd_two horder a b).eq]⟩
  have hstab : stabilizer F.blockPerm.range i = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro a ha
    apply eq_of_smul_eq_smul (α := I)
    intro j
    rw [one_smul, ← mem_stabilizer_iff]
    obtain ⟨b, rfl⟩ := exists_smul_eq F.blockPerm.range i j
    exact le_stabilizer_smul_right b i ha
  simpa only [hstab, Subgroup.index_bot] using
    index_stabilizer_of_transitive F.blockPerm.range i

/-- For an elementary abelian top, every actual normal image needs at
most the binary logarithm of the block count. -/
theorem CyclicBlockCoordinates.normalGen_image_le_log_of_elementary_top
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (i : I) (hpow : ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (k : ℕ) (hcard : Nat.card I = 2^k) :
    normalGenerationNumber (N.map F.blockPerm.rangeRestrict) ≤ k := by
  let f := F.blockPerm.rangeRestrict
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance f F.blockPerm.rangeRestrict_surjective
  have htcard : Nat.card F.blockPerm.range = 2^k := (F.card_top_range_of_elementary i hpow).trans hcard
  apply (normalGen_le_subgroup_rank (N.map f)).trans
  apply (rank_le_natLog_card (N.map f)).trans
  exact ((Nat.log_mono_right (N.map f).card_le_card_group).trans_eq
    (htcard ▸ Nat.log_pow (by decide : 1 < (2:ℕ)) k))

end Erdos1162

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGen_image_le_log_of_elementary_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.CyclicBlockCoordinates.normalGen_image_le_log_of_elementary_top

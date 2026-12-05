module

public import Erdos1162.PrimitiveBudgetCensus

/-!
# Rank and count bounds for mixed primitive block towers

Assuming `MixedBlockRankIncrement`, `deep_mixed_block_sublinear_rank` propagates sublinear rank from
the base through finite towers of arbitrary depth. Given `MixedBlockRankIncrement`,
`MixedBlockCensusStep`, and sublinear rank and subquadratic log counts at the base,
`deep_mixed_block_subquadratic` propagates the count bound through the tower. Assuming both local
bounds and the block comparison for every `q` satisfying `BlockOrderLogSublinear q`,
`large_transitive_recurrence_of_mixed_blocks` finds `W` such that eventually the family ratio for
subgroups with an orbit of size in `[W,n]` is at most `3·2^(-n/256)/n` times the sum of total ratios
in smaller degrees.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

abbrev LabelledTransitiveFamily (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) (w : ℕ) :=
  {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ P w U}

/-- The local rank estimate adds arbitrarily little to the degree-normalized
rank when passing from the actual top to the whole action. -/
@[expose] def MixedBlockRankIncrement (q : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ U : Subgroup (Perm (Fin w)),
    ∀ [IsPretransitive U (Fin w)] {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B),
    hB.SatisfiesOrderBudget q → (Group.rank U:ℝ) ≤ Group.rank hB.Top+ε*w

/-- The cost beyond the labelled top census is subquadratic at each layer. -/
def MixedBlockCensusStep (q : ℕ → ℕ) : Prop :=
  ∀ P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop, TransitiveFamilySublinearRank P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      (∀ s ≤ w/2, (Nat.card (LabelledTransitiveFamily P s):ℝ) ≤ T) →
      (Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w):ℝ) ≤
        T*(2:ℝ)^(ε*(w:ℝ)^2/2)

/-- The local rank estimate can be summed through towers of unbounded depth
since an actual minimal block top has at most half the original degree. -/
theorem deep_mixed_block_sublinear_rank {q : ℕ → ℕ}
    {Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (hlocal : MixedBlockRankIncrement q)
    (hBase : TransitiveFamilySublinearRank Base) :
    TransitiveFamilySublinearRank (DeepMixedBlockTower q Base) := by
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hlocal (δ/2) (by positivity)).and (hBase δ hδ))
  let K := N.factorial
  have hfinite (w : ℕ) (hw : w ≤ N) (U : Subgroup (Perm (Fin w))) : (Group.rank U:ℝ) ≤ K := by
    have hcard : Nat.card U ≤ K := U.card_le_card_group.trans (by
      rw [Nat.card_perm,Nat.card_fin]
      exact Nat.factorial_le hw)
    have hr := (rank_le_natLog_card U).trans ((Nat.log_mono_right
      (hcard.trans K.lt_two_pow_self.le)).trans_eq (Nat.log_pow (by decide) _))
    exact_mod_cast hr
  have hall (w : ℕ) (U : Subgroup (Perm (Fin w))) (ht : IsPretransitive U (Fin w))
      (hU : DeepMixedBlockTower q Base w U) : (Group.rank U:ℝ) ≤ δ*w+K := by
    induction w using Nat.strong_induction_on with
    | h w ih =>
      by_cases hw : N ≤ w
      · rcases deep_mixed_block_tower_iff.mp hU with hB | ⟨ht',x,B,hB,hD,hQ⟩
        · exact ((hN w hw).2 U ht hB).trans (le_add_of_nonneg_right (by positivity))
        · let : IsPretransitive U (Fin w) := ht'
          let s := Nat.card (blockSystem U B)
          let e := hB.topNumbering
          let eQ := numberedGroupEquiv hB.Top e
          have hprod : Nat.card B*s = w := by simpa only [Nat.card_fin] using hB.card_mul_card_blockSystem
          have hsw : 2*s ≤ w := (Nat.mul_le_mul_right s hB.two_le_card).trans_eq hprod
          have hpos : 0 < s := by have := hB.two_le_card_blockSystem; omega
          have hs : s < w := by omega
          have hhalf : (2:ℝ)*s ≤ w := by exact_mod_cast hsw
          have htop : (Group.rank hB.Top:ℝ) ≤ δ*s+K := by
            rw [Group.rank_congr eQ]
            exact ih s hs _ (isPretransitive_numberedGroup_iff.mpr hB.top_pretransitive) hQ
          have hl := (hN w hw).1 U hB hD
          have hδs := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ δ/2)
          nlinarith only [htop,hl,hδs]
      · exact (hfinite w (by omega) U).trans (le_add_of_nonneg_left (by positivity))
  filter_upwards [eventually_ge_atTop ⌈(K:ℝ)/δ⌉₊] with w hw
  intro U ht hU
  have hK : (K:ℝ)/δ ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hw)
  have hw' := (div_le_iff₀ hδ).mp hK
  have hr := hall w U ht hU
  dsimp [δ] at hw' hr
  nlinarith only [hr,hw']

private theorem labelled_transitive_count_le_union {F G H : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (w : ℕ) (h : ∀ U, F w U → G w U ∨ H w U) :
    Nat.card (LabelledTransitiveFamily F w) ≤
      Nat.card (LabelledTransitiveFamily G w) + Nat.card (LabelledTransitiveFamily H w) := by
  let A : Set (Subgroup (Perm (Fin w))) := {U | IsPretransitive U (Fin w) ∧ F w U}
  let B : Set (Subgroup (Perm (Fin w))) := {U | IsPretransitive U (Fin w) ∧ G w U}
  let C : Set (Subgroup (Perm (Fin w))) := {U | IsPretransitive U (Fin w) ∧ H w U}
  have hs : A ⊆ B ∪ C := by
    rintro U ⟨ht,hU⟩
    rcases h U hU with hB | hC
    · exact Or.inl ⟨ht,hB⟩
    · exact Or.inr ⟨ht,hC⟩
  change Nat.card A ≤ Nat.card B + Nat.card C
  simp only [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hs (B ∪ C).toFinite).trans (Set.ncard_union_le B C)

private theorem eventually_two_le_quadratic_power {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, 2 ≤ (2:ℝ)^(ε*(w:ℝ)^2/4) := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈(4:ℝ)/ε⌉₊)] with w hw
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast (le_max_left _ _).trans hw
  have hwε : (4:ℝ)/ε ≤ (w:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hw)
  have hp : (w:ℝ) ≤ (w:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hw₁ (show 0 ≤ (w:ℝ) by positivity)]
  calc
    (2:ℝ) = (2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      nlinarith only [(div_le_iff₀ hε).mp hwε,mul_le_mul_of_nonneg_left hp hε.le])

/-- A subquadratic count at each layer and terminal group yields a uniform
subquadratic count for the complete family of original block towers. -/
theorem deep_mixed_block_subquadratic {q : ℕ → ℕ}
    {Base : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop}
    (hrank : MixedBlockRankIncrement q) (hcensus : MixedBlockCensusStep q)
    (hBaseRank : TransitiveFamilySublinearRank Base)
    (hBaseCard : HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily Base w))) :
    HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily (DeepMixedBlockTower q Base) w)) := by
  intro ε hε
  obtain ⟨A,hA,hBase⟩ := hBaseCard ε hε
  let P := DeepMixedBlockTower q Base
  let count (s : ℕ) := Nat.card (LabelledTransitiveFamily P s)
  have hr : TransitiveFamilySublinearRank P := deep_mixed_block_sublinear_rank hrank hBaseRank
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hcensus P hr ε hε).and (eventually_two_le_quadratic_power hε))
  let M := max 2 N
  let S := ∑ w ∈ Finset.range M, (count w:ℝ)
  let B := 2*A+1+S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : A ≤ B/2 := by dsimp [B]; linarith only [hS]
  have hSB : S ≤ B := by dsimp [B]; linarith only [hA]
  refine ⟨B,hB,?_⟩
  intro w
  change (count w:ℝ) ≤ _
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases hw : M ≤ w
    · have hNw : N ≤ w := (le_max_right _ _).trans hw
      let E := (2:ℝ)^(ε*(w:ℝ)^2/4)
      have hpow : 2 ≤ E := (hN w hNw).2
      have htop (s : ℕ) (hs : s ≤ w/2) : (count s:ℝ) ≤ B*E := by
        apply (ih s (by have := (le_max_left 2 N).trans hw; omega)).trans
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hB
        have hs' : (s:ℝ)*2 ≤ w := by exact_mod_cast (show s*2 ≤ w by omega)
        have hp := pow_le_pow_left₀ (show 0 ≤ (s:ℝ)*2 by positivity) hs' 2
        nlinarith only [mul_le_mul_of_nonneg_left hp hε.le]
      have hLayer := (hN w hNw).1 (B*E) (by positivity) htop
      have hsmall : (B*E)*(2:ℝ)^(ε*(w:ℝ)^2/2) ≤ B/2*(2:ℝ)^(ε*(w:ℝ)^2) := by
        calc
          _ = (B/2*(2:ℝ)^(3*ε*(w:ℝ)^2/4))*2 := by
            dsimp only [E]
            rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),
              show ε*(w:ℝ)^2/4+ε*(w:ℝ)^2/2 = 3*ε*(w:ℝ)^2/4 by ring]
            ring
          _ ≤ (B/2*(2:ℝ)^(3*ε*(w:ℝ)^2/4))*E :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by
            dsimp only [E]
            rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),
              show 3*ε*(w:ℝ)^2/4+ε*(w:ℝ)^2/4 = ε*(w:ℝ)^2 by ring]
      have hbase := (hBase w).trans (mul_le_mul_of_nonneg_right hAB
        (show 0 ≤ (2:ℝ)^(ε*(w:ℝ)^2) by positivity))
      have hUnion : (count w:ℝ) ≤ (Nat.card (LabelledTransitiveFamily Base w):ℝ) +
          (Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w):ℝ) := by
        exact_mod_cast labelled_transitive_count_le_union w (fun _ h => deep_mixed_block_tower_iff.mp h)
      exact hUnion.trans ((add_le_add hbase (hLayer.trans hsmall)).trans_eq (by ring))
    · have hp : (count w:ℝ) ≤ S :=
        Finset.single_le_sum (f := fun u => (count u:ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hw))
      exact (hp.trans hSB).trans (le_mul_of_one_le_right hB (Real.one_le_rpow (by norm_num) (by positivity)))

/-- The three local block estimates give the eventual large-orbit recurrence
once combined with the unconditional primitive order theorem. -/
theorem large_transitive_recurrence_of_mixed_blocks
    (hlocal : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → MixedBlockRankIncrement q)
    (hcensus : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → MixedBlockCensusStep q)
    (hcomparison : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q →
      ∀ P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop,
        TransitiveFamilySublinearRank P → LargeTransitiveComparisonFor (MixedBlockTop q P)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨q,hq,hu⟩ := uniform_primitive_order_budget
  let Base := PrimitiveBudgetTerminal q
  let P := DeepMixedBlockTower q Base
  have hBase := primitive_budget_terminal_sublinear_rank hq
  have hRank : TransitiveFamilySublinearRank P := deep_mixed_block_sublinear_rank (hlocal q hq) hBase
  have hDeep : HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily P w)) :=
    deep_mixed_block_subquadratic (hlocal q hq) (hcensus q hq) hBase
      (primitive_budget_terminal_subquadratic hq)
  have hCount : HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w)) := by
    intro ε hε
    obtain ⟨B,hB,hd⟩ := hDeep ε hε
    refine ⟨B,hB,fun w => ?_⟩
    let f (U : LabelledTransitiveFamily (MixedBlockTop q P) w) : LabelledTransitiveFamily P w :=
      ⟨U.val,U.property.1,deep_mixed_block_tower_iff.mpr (Or.inr U.property.2)⟩
    have hf : Function.Injective f := fun U V h => Subtype.ext (congrArg (fun V : LabelledTransitiveFamily P w => V.val) h)
    exact (by exact_mod_cast Nat.card_le_card_of_injective f hf :
      (Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w):ℝ) ≤
        Nat.card (LabelledTransitiveFamily P w)).trans (hd w)
  obtain ⟨Wi,hi⟩ := transitive_orbit_recurrence_for (MixedBlockTop q P) hCount (hcomparison q hq P hRank)
  have hI : ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc Wi n,
      HasTransitiveOrbitWith w (fun U => ¬IsPreprimitive U (Fin w)) H) ≤
        (2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
    filter_upwards [hi] with n hn
    apply (familyRatio_mono n ?_).trans hn
    rintro H ⟨w,hw,U,⟨ht,hU⟩,u,he⟩
    exact ⟨w,hw,U,⟨ht,mixed_block_top_of_uniform_primitive hu U ht hU⟩,u,he⟩
  obtain ⟨Wp,hp⟩ := large_primitive_orbit_recurrence
  refine ⟨max Wp Wi,?_⟩
  have h := transitive_orbit_recurrence_of_primitive_and_imprimitive Wp Wi 2 1 hp
    (by simpa only [one_mul] using hI)
  norm_num at h ⊢
  exact h

end Erdos1162

/-- info: 'Erdos1162.large_transitive_recurrence_of_mixed_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_transitive_recurrence_of_mixed_blocks

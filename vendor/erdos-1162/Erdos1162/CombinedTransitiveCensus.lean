module

public import Erdos1162.AlternatingBlockCensusStep
public import Erdos1162.MixedPrimitiveBlockBounds

/-!
# Transitive census with sparse and alternating layers

`SparseTransitiveCensusStep q` asserts that for every `ε > 0` and large `w`, the transitive groups
of degree `w` with a minimal block `B` whose induced component has order at most `2^(q |B|)` number
at most `2^(εw²)` times the largest transitive count in degrees up to `w / 2`. With
`BlockOrderLogSublinear q` and `UniformPrimitiveOrderBudget q` it gives a subquadratic transitive
census (`transitive_census_of_sparse_step`). Assuming the step and the mixed rank and comparison
estimates for all `q` with `BlockOrderLogSublinear q`,
`large_transitive_recurrence_of_combined_census` bounds the family ratio of subgroups with a
transitive orbit of size from some `W` to `n` by `3 · 2^(-n/256) / n` times the sum of earlier total
ratios, for large `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv Filter MulAction
open scoped BigOperators Pointwise

/-- A literal minimal block with a local component satisfying the given
logarithmic order budget. -/
def HasSparseOrderBlock (q : ℕ → ℕ) (w : ℕ) (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    let := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧
      Nat.card (inducedGroup (stabilizer U B) B) ≤ 2^(q (Nat.card B))

/-- The sparse layer consumes one menu on smaller degrees, with a
subquadratic overhead in the degree of the original action. -/
def SparseTransitiveCensusStep (q : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
    (∀ s ≤ w/2, (Nat.card (transitiveSubgroups s):ℝ) ≤ T) →
    (Nat.card {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val}:ℝ) ≤
      T*(2:ℝ)^(ε*(w:ℝ)^2)

private theorem transitive_count_le_terminal_sparse_alternating {q : ℕ → ℕ}
    (hU : UniformPrimitiveOrderBudget q) (w : ℕ) :
    Nat.card (transitiveSubgroups w) ≤
      Nat.card (LabelledTransitiveFamily (PrimitiveBudgetTerminal q) w) +
      Nat.card {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val} +
      Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val} := by
  classical
  let A := LabelledTransitiveFamily (PrimitiveBudgetTerminal q) w
  let B := {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val}
  let C := {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}
  let forget : (A ⊕ B) ⊕ C → Subgroup (Perm (Fin w)) :=
    Sum.elim (Sum.elim Subtype.val (fun U => U.val.val)) (fun U => U.val.val)
  have pick (U : transitiveSubgroups w) : ∃ x, forget x = U.val := by
    rcases deep_mixed_block_tower_iff.mp (deep_mixed_block_of_uniform_primitive hU w U.val U.property)
      with h | ⟨ht,x,D,hD,hBudget,_⟩
    · exact ⟨Sum.inl (Sum.inl ⟨U.val,U.property,h⟩),rfl⟩
    · let := ht
      rcases hBudget with h | ⟨hr,hAlt⟩
      · have hc : Nat.card (inducedGroup (stabilizer U.val D) D) ≤ 2^(q (Nat.card D)) :=
          hD.card_finBaseGroup.symm.trans_le h
        exact ⟨Sum.inl (Sum.inr ⟨U,ht,x,D,hD,hc⟩),rfl⟩
      · exact ⟨Sum.inr ⟨U,ht,x,D,hD,hr,hAlt⟩,rfl⟩
  let enc (U : transitiveSubgroups w) := (pick U).choose
  have hi : Function.Injective enc := fun U V h => Subtype.ext
    ((pick U).choose_spec.symm.trans ((congrArg forget h).trans (pick V).choose_spec))
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective enc hi

private theorem eventually_const_le_quad_exp {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D ≤ (2:ℝ)^(ε*(n:ℝ)^2) := by
  obtain ⟨k,hk⟩ := exists_nat_ge D
  filter_upwards [eventually_ge_atTop (max 1 ⌈(k:ℝ)/ε⌉₊)] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hkn : (k:ℝ)/ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(k:ℝ)/ε⌉₊ ≤ n by omega))
  have hpow : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
  apply (hk.trans hpow).trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := (div_le_iff₀ hε).mp hkn
  have h' := mul_le_mul_of_nonneg_right hn1 (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [h,mul_le_mul_of_nonneg_left h' hε.le]

/-- An arbitrary mixture of sparse and alternating layers has a subquadratic
labelled census. Alternating layers may use two smaller menus. The linear
term in the induction budget pays for all finitely many initial degrees. -/
theorem transitive_census_of_sparse_step {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q)
    (hu : UniformPrimitiveOrderBudget q) (hsparse : SparseTransitiveCensusStep q) :
    HasSubquadraticExponent (fun w => Nat.card (transitiveSubgroups w)) := by
  apply hasSubquadraticExponent_of_eventually_le
  intro δ hδ
  let ε := δ/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨A,hA,hTerminal⟩ := primitive_budget_terminal_subquadratic hq (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hsparse (ε/2) (by positivity)).and
      ((natural_alternating_census_step (ε := ε/4) (by positivity)).and
        ((eventually_const_le_quad_exp (show 0 < ε/4 by positivity) A).and
          (eventually_const_le_quad_exp (show 0 < ε/4 by positivity) 3))))
  let c (w : ℕ) := Nat.card (transitiveSubgroups w)
  let M := max 2 N
  let K := ∑ w ∈ Finset.range M, c w
  have hall (w : ℕ) : (c w:ℝ) ≤ (2:ℝ)^(ε*(w:ℝ)^2+(K:ℝ)*w) := by
    induction w using Nat.strong_induction_on with
    | h w ih =>
      by_cases hw : M ≤ w
      · have hw2 : 2 ≤ w := (le_max_left ..).trans hw
        have hwN : N ≤ w := (le_max_right ..).trans hw
        obtain ⟨hSparse,hAlt,hAexp,h3⟩ := hN w hwN
        let T := (2:ℝ)^(ε*(w:ℝ)^2/4+(K:ℝ)*w/2)
        let Z := (2:ℝ)^(3*ε*(w:ℝ)^2/4+(K:ℝ)*w)
        have hchild (s : ℕ) (hs : s ≤ w/2) : (c s:ℝ) ≤ T := by
          apply (ih s (by omega)).trans
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hle : (s:ℝ)*2 ≤ w := by exact_mod_cast (show s*2 ≤ w by omega)
          have hsq := pow_le_pow_left₀ (show 0 ≤ (s:ℝ)*2 by positivity) hle 2
          nlinarith only [mul_le_mul_of_nonneg_left hsq hε.le,
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) K)]
        have hsp := hSparse T (by dsimp [T]; positivity) hchild
        have ha := hAlt T (by dsimp [T]; positivity) hchild
        have hzsp : T*(2:ℝ)^((ε/2)*(w:ℝ)^2) ≤ Z := by
          dsimp only [T,Z]
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) w)]
        have hza : T^2*(2:ℝ)^((ε/4)*(w:ℝ)^2) = Z := by
          dsimp only [T,Z]
          rw [pow_two,← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
          congr 1
          ring
        have hb := (hTerminal w).trans (mul_le_mul_of_nonneg_right hAexp (by positivity))
        have hzb : (2:ℝ)^((ε/4)*(w:ℝ)^2)*(2:ℝ)^((ε/2)*(w:ℝ)^2) ≤ Z := by
          dsimp only [Z]
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) w)]
        have hallNat := transitive_count_le_terminal_sparse_alternating hu w
        have hallReal : (c w:ℝ) ≤
            (Nat.card (LabelledTransitiveFamily (PrimitiveBudgetTerminal q) w):ℝ) +
            (Nat.card {U : transitiveSubgroups w // HasSparseOrderBlock q w U.val}:ℝ) +
            (Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}:ℝ) := by
          exact_mod_cast hallNat
        calc
          _ ≤ Z+Z+Z := hallReal.trans (add_le_add (add_le_add (hb.trans hzb) (hsp.trans hzsp)) (ha.trans_eq hza))
          _ = 3*Z := by ring
          _ ≤ (2:ℝ)^((ε/4)*(w:ℝ)^2)*Z := mul_le_mul_of_nonneg_right h3 (by dsimp [Z]; positivity)
          _ = _ := by
            dsimp only [Z]
            rw [← Real.rpow_add (by norm_num)]
            congr 1
            ring
      · by_cases h0 : w = 0
        · subst w
          have hzero : Nat.card (transitiveSubgroups 0) ≤ 1 :=
            (Finite.card_le_one_iff_subsingleton).mpr inferInstance
          simpa [c]
            using (show (Nat.card (transitiveSubgroups 0):ℝ) ≤ 1 by exact_mod_cast hzero)
        · have hK : c w ≤ K := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_of_not_ge hw))
          have h2 : (K:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast K.lt_two_pow_self.le
          apply (show (c w:ℝ) ≤ K by exact_mod_cast hK).trans (h2.trans ?_)
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hw1 : (1:ℝ) ≤ w := by exact_mod_cast (show 1≤w by omega)
          nlinarith only [mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg (α := ℝ) K),
            mul_nonneg hε.le (sq_nonneg (w:ℝ))]
  filter_upwards [eventually_ge_atTop ⌈(K:ℝ)/ε⌉₊] with w hw
  apply (hall w).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hk : (K:ℝ)/ε ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast hw)
  have hk' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hk) (Nat.cast_nonneg (α := ℝ) w)
  dsimp only [ε] at hk' ⊢
  nlinarith only [hk']

/-- The sparse smaller-degree census can be paired with the native mixed
rank and comparison estimates. The alternating census is supplied internally. -/
theorem large_transitive_recurrence_of_combined_census
    (hSparse : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → SparseTransitiveCensusStep q)
    (hlocal : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q → MixedBlockRankIncrement q)
    (hcomparison : ∀ q : ℕ → ℕ, BlockOrderLogSublinear q →
      ∀ P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop,
        TransitiveFamilySublinearRank P → LargeTransitiveComparisonFor (MixedBlockTop q P)) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨q,hq,hu⟩ := uniform_primitive_order_budget
  let P := DeepMixedBlockTower q (PrimitiveBudgetTerminal q)
  have hRank : TransitiveFamilySublinearRank P := deep_mixed_block_sublinear_rank (hlocal q hq)
    (primitive_budget_terminal_sublinear_rank hq)
  have hCount := transitive_census_of_sparse_step hq hu (hSparse q hq)
  have hMenu : HasSubquadraticExponent (fun w => Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w)) := by
    intro ε hε
    obtain ⟨A,hA,h⟩ := hCount ε hε
    refine ⟨A,hA,fun w => ?_⟩
    let f (U : LabelledTransitiveFamily (MixedBlockTop q P) w) : transitiveSubgroups w :=
      ⟨U.val,U.property.1⟩
    have hf : Function.Injective f := by
      intro U V he
      have he' := congrArg Subtype.val he
      exact Subtype.ext he'
    have hc : (Nat.card (LabelledTransitiveFamily (MixedBlockTop q P) w):ℝ) ≤
        Nat.card (transitiveSubgroups w) := by
      exact_mod_cast Nat.card_le_card_of_injective f hf
    exact hc.trans (h w)
  obtain ⟨Wi,hi⟩ := transitive_orbit_recurrence_for (MixedBlockTop q P) hMenu (hcomparison q hq P hRank)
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

/-- info: 'Erdos1162.large_transitive_recurrence_of_combined_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_transitive_recurrence_of_combined_census

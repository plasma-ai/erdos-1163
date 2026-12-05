module

public import Erdos1162.HyperplaneCount
public import Erdos1162.OrderComparison
public import Erdos1162.ProjectionFunctionals
public import Erdos1162.SubspaceDimension
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Random binary subspaces and surjective projections

Put `q = ⌊R/4⌋`. A uniformly random subspace of `𝔽₂^R` lies in the kernel of a fixed nonzero linear
form with probability at most `5 * (1/2)^q` (`uniformFraction_kernel_le`). For a finite family
indexed by `ι` of surjections onto binary spaces of dimension at most four, the probability that
some restriction to the subspace fails to be onto is at most `80 * |ι| * (1/2)^q`
(`uniformFraction_projection_failure_le`), and `R * (1/2)^q` tends to zero as `R` tends to infinity
(`tendsto_rank_mul_half_pow_quarter`).
-/

public section

namespace Erdos1162

private abbrev BinarySubspace (R : ℕ) := Submodule (ZMod 2) (Fin R → ZMod 2)

private theorem highRank_kernel_card_le (R q : ℕ) (g : (Fin R → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hg : g ≠ 0) :
    Nat.card {S : BinarySubspace R // S ≤ LinearMap.ker g ∧ q ≤ Module.finrank (ZMod 2) S} *
      2 ^ q ≤ Nat.card (BinarySubspace R) := by
  classical
  let rank (S : BinarySubspace R) := Module.finrank (ZMod 2) S
  let B := Finset.univ.filter (fun S : BinarySubspace R => S ≤ LinearMap.ker g)
  let T := (Finset.range (R + 1)).filter (fun i => q ≤ i)
  have hrank (S : BinarySubspace R) : rank S < R + 1 :=
    Nat.lt_succ_of_le (by simpa [rank] using S.finrank_le)
  have he : Nat.card {S : BinarySubspace R // S ≤ LinearMap.ker g ∧ q ≤ rank S} =
      ∑ k ∈ T, Nat.card {S : BinarySubspace R // rank S = k ∧ S ≤ LinearMap.ker g} := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, B, T, Finset.filter_filter,
      and_comm, hrank] using (Finset.sum_card_fiberwise_eq_card_filter B T rank).symm
  rw [he, Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ T, binaryRankCount R k := by
      apply Finset.sum_le_sum
      intro k hk
      have hq : q ≤ k := (Finset.mem_filter.mp hk).2
      apply le_trans _ (rankCount_in_ker_le R k g hg)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq)
    _ = Nat.card {S : BinarySubspace R // q ≤ rank S} :=
      (card_binarySubspace_rank_event R (fun k => q ≤ k)).symm
    _ ≤ _ := Finite.card_subtype_le _

/-- A fixed nonzero binary form rarely vanishes on a uniform random subspace. -/
theorem uniformFraction_kernel_le (R : ℕ) (g : (Fin R → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hg : g ≠ 0) :
    uniformFraction (fun S : Submodule (ZMod 2) (Fin R → ZMod 2) => S ≤ LinearMap.ker g) ≤
      5 * (1 / 2 : ℝ) ^ (R / 4) := by
  classical
  let q := R / 4
  let rank (S : BinarySubspace R) := Module.finrank (ZMod 2) S
  let Bad := {S : BinarySubspace R | S ≤ LinearMap.ker g}
  let Tail := {S : BinarySubspace R | (q : ℝ) ≤ |(rank S : ℝ) - R / 2|}
  let High := {S : BinarySubspace R | S ≤ LinearMap.ker g ∧ q ≤ rank S}
  have hs : Bad ⊆ Tail ∪ High := by
    intro S hS
    by_cases hk : q ≤ rank S
    · exact Or.inr ⟨hS, hk⟩
    · left
      change (q : ℝ) ≤ |(rank S : ℝ) - R / 2|
      apply le_abs.mpr (Or.inr ?_)
      have hq : 4 * q ≤ R := by dsimp [q]; omega
      have h₁ : 4 * (q : ℝ) ≤ R := by exact_mod_cast hq
      have h₂ : (rank S : ℝ) < q := by exact_mod_cast (Nat.lt_of_not_ge hk)
      linarith
  have hcount : Bad.ncard ≤ Tail.ncard + High.ncard :=
    (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  have hpos : 0 < (Nat.card (BinarySubspace R) : ℝ) := by exact_mod_cast Nat.card_pos
  have hhigh : (High.ncard : ℝ) / Nat.card (BinarySubspace R) ≤ (1 / 2 : ℝ) ^ q := by
    rw [div_pow, one_pow, div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast highRank_kernel_card_le R q g hg
  have hlow : (Tail.ncard : ℝ) / Nat.card (BinarySubspace R) ≤ 4 * (1 / 2 : ℝ) ^ q :=
    subspaceDimension_tail_le R q
  change (Bad.ncard : ℝ) / Nat.card (BinarySubspace R) ≤ _
  have hcount' : (Bad.ncard : ℝ) ≤ Tail.ncard + High.ncard := by exact_mod_cast hcount
  have h := div_le_div_of_nonneg_right hcount' hpos.le
  rw [add_div] at h
  change _ ≤ 5 * (1 / 2 : ℝ) ^ q
  linarith

/-- The probability that a random binary subspace misses any orbit quotient
is exponentially small, uniformly over the individual quotient maps. -/
theorem uniformFraction_projection_failure_le (R : ℕ) {ι : Type*} [Finite ι]
    {d : ι → ℕ} (hd : ∀ i, d i ≤ 4)
    (p : ∀ i, (Fin R → ZMod 2) →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hp : ∀ i, Function.Surjective (p i)) :
    uniformFraction (fun S : Submodule (ZMod 2) (Fin R → ZMod 2) => ∃ i, S.map (p i) ≠ ⊤) ≤
      80 * (Nat.card ι : ℝ) * (1 / 2 : ℝ) ^ (R / 4) := by
  classical
  let := Fintype.ofFinite (ProjectionWitness d)
  let B (w : ProjectionWitness d) :=
    {S : BinarySubspace R | S ≤ LinearMap.ker (projectionFunctional p w)}
  have he : {S : BinarySubspace R | ∃ i, S.map (p i) ≠ ⊤} = ⋃ w, B w := by
    ext S
    simpa [B] using projection_failure_iff p S
  change (({S : BinarySubspace R | ∃ i, S.map (p i) ≠ ⊤}).ncard : ℝ) / _ ≤ _
  rw [he]
  have h := Set.ncard_iUnion_le_of_fintype B
  have hcard : (((⋃ w, B w).ncard : ℕ) : ℝ) ≤ ∑ w, ((B w).ncard : ℝ) := by exact_mod_cast h
  calc
    _ ≤ (∑ w, ((B w).ncard : ℝ)) / Nat.card (BinarySubspace R) :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ w, (B w).ncard / (Nat.card (BinarySubspace R) : ℝ) := Finset.sum_div ..
    _ ≤ ∑ _ : ProjectionWitness d, 5 * (1 / 2 : ℝ) ^ (R / 4) := by
      apply Finset.sum_le_sum
      intro w _
      exact uniformFraction_kernel_le R (projectionFunctional p w) (projectionFunctional_ne_zero p hp w)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hcast : (Nat.card (ProjectionWitness d) : ℝ) ≤ 16 * (Nat.card ι : ℝ) := by
        exact_mod_cast projectionWitness_card_le d hd
      calc
        _ ≤ (16 * (Nat.card ι : ℝ)) * (5 * (1 / 2 : ℝ) ^ (R / 4)) :=
          mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = _ := by ring



open Filter Topology

/-- A linear number of tests still has negligible total error at the quarter-rank cutoff. -/
theorem tendsto_rank_mul_half_pow_quarter :
    Tendsto (fun R : ℕ => (R : ℝ) * (1 / 2 : ℝ) ^ (R / 4)) atTop (𝓝 0) := by
  have hquarter : Tendsto (fun R : ℕ => R / 4) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨4 * b, fun R hR => by omega⟩
  have h₁ := (tendsto_self_mul_const_pow_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).comp hquarter
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).comp hquarter
  have h := (h₁.const_mul 4).add (h₂.const_mul 3)
  simp only [mul_zero, add_zero, Function.comp_apply] at h
  apply squeeze_zero (fun R => by positivity) _ h
  intro R
  have hR : (R : ℝ) ≤ 4 * ((R / 4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show R ≤ 4 * (R / 4) + 3 by omega)
  have hb := mul_le_mul_of_nonneg_right hR (show 0 ≤ (1 / 2 : ℝ) ^ (R / 4) by positivity)
  linarith

end Erdos1162

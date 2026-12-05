module

public import Erdos1162.EvenPrimitivePredecessor
public import Erdos1162.LargeNaturalAlternatingDeletion
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Even forward rows for natural alternating local actions

A permutation group of degree `w ≥ 3` containing the alternating group is primitive
(`natural_alternating_supergroup_isPreprimitive`). For `w ≥ 5` and a fixed `U ≤ S_w` containing
`A_w`, `fixed_natural_alternating_even_row` bounds the family ratio of subgroups of `S_n` inducing
`U`, for all large even `n`, by `C 2^(-n/16) / n` times the sum of the total ratios in degrees below
`n`, and `fixed_natural_alternating_even_polynomial` turns this into an inverse-polynomial forward
row of every degree. `bounded_natural_alternating_even_polynomial` sums these rows over all such
actions of width at least five and below `W`.
-/

@[expose] public section

open Equiv Filter MulAction
open scoped BigOperators Pointwise Topology

namespace Erdos1162

/-- Containing the natural alternating action in degree at least three makes
the whole local action primitive. -/
theorem natural_alternating_supergroup_isPreprimitive {w : ℕ} (hw : 3 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    IsPreprimitive U (Fin w) := by
  let A := alternatingGroup (Fin w)
  let : IsPreprimitive A (Fin w) :=
    alternatingGroup.isPreprimitive_of_three_le_card (Fin w) (by simpa using hw)
  refine { exists_smul_eq := ?_, isTrivialBlock_of_isBlock := ?_ }
  · intro x y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A x y
    exact ⟨Subgroup.inclusion hU a, ha⟩
  · intro B hB
    apply IsPreprimitive.isTrivialBlock_of_isBlock (G := A)
    intro a b hab
    exact hB (g₁ := Subgroup.inclusion hU a) (g₂ := Subgroup.inclusion hU b) hab

/-- The fixed natural alternating or symmetric local action has exponential
saving in even ambient degree. -/
theorem fixed_natural_alternating_even_row {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        C * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) / n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  let A := alternatingGroup (Fin w)
  let M := A.subgroupOf U
  let : M.Normal := inferInstance
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simpa using hw)
  let e : M ≃* A := Subgroup.subgroupOfEquivOfLe hU
  let : IsSimpleGroup M := e.isSimpleGroup
  have hmin (K : Subgroup U) (hK : K.Normal) (hKM : K ≤ M) : K = ⊥ ∨ K = M := by
    let : K.Normal := hK
    rcases Subgroup.Normal.eq_bot_or_eq_top (K.subgroupOf M) with h | h
    · left
      rw [← Subgroup.map_subgroupOf_eq_of_le hKM, h, Subgroup.map_bot]
    · exact Or.inr (le_antisymm hKM (Subgroup.subgroupOf_eq_top.mp h))
  have hnc : ¬ IsMulCommutative M := by
    intro hcomm
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    have hmem : a ∈ Subgroup.center A := by
      apply Subgroup.mem_center_iff.mpr
      intro b
      apply e.symm.injective
      simpa only [map_mul] using hcomm.is_comm.comm (e.symm b) (e.symm a)
    have hcenter : Subgroup.center A = ⊥ := alternatingGroup.center_eq_bot
      (by simpa using (show 4 ≤ w by omega))
    exact ha (by simpa only [hcenter, Subgroup.mem_bot] using hmem)
  let x : Fin w := ⟨0, by omega⟩
  exact primitive_nonabelian_minimal_normal_even_ambient_row U
    (natural_alternating_supergroup_isPreprimitive (by omega) U hU) x M hmin hnc

/-- Each fixed natural alternating or symmetric action gives an even
polynomial forward row of any prescribed degree. -/
theorem fixed_natural_alternating_even_polynomial {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K / ((n + 1 : ℕ) : ℝ) ^ k *
          (1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True)) := by
  obtain ⟨C, hC, hrow⟩ := fixed_natural_alternating_even_row hw U hU
  refine ⟨C * (2 : ℝ) ^ k, by positivity, ?_⟩
  filter_upwards [hrow, eventually_ge_atTop 1,
    eventually_shifted_pow_le_mul_two_rpow 1 k (c := 1 / 16) (by norm_num)]
    with n hn h₁ hpoly he
  replace hpoly : ((n + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) ≤
      ((1 + 1 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (-((1 / 16 : ℝ) / 2) * n) := by
    have h := mul_le_mul_of_nonneg_right hpoly
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 16 : ℝ) * n))
    rwa [mul_assoc, ← Real.rpow_add (by norm_num),
      show (1 / 16 : ℝ) * n / 2 + -(1 / 16) * n = -((1 / 16) / 2) * n by ring] at h
  let B : ℝ := ((n + 1 : ℕ) : ℝ) ^ k
  have hB : 0 < B := by dsimp [B]; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast h₁
  have hsmall : (2 : ℝ) ^ (-((1 / 16 : ℝ) / 2) * n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : B * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) ≤ (2 : ℝ) ^ k := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity) hsmall)
    simpa only [B, Nat.reduceAdd, Nat.cast_ofNat] using hpoly
  have hdiv : (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) ≤ (2 : ℝ) ^ k / B := by
    apply (le_div_iff₀ hB).mpr
    rwa [mul_comm]
  have hcoeff : C * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) / n ≤ (C * (2 : ℝ) ^ k) / B := by
    calc
      _ ≤ C * (2 : ℝ) ^ (-(1 / 16 : ℝ) * n) := div_le_self (by positivity) hn'
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv hC
  have hprefix : (∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) ≤
      1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True) := by
    rw [Finset.sum_range_succ]
    exact (le_add_of_nonneg_right (familyRatio_nonneg n _)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact (hn he).trans (mul_le_mul hcoeff hprefix
    (Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)) (by positivity))

/-- Sum the even polynomial rows over the finite menu of alternating and
symmetric actions below a given width. -/
theorem bounded_natural_alternating_even_polynomial (W k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ w, 5 ≤ w ∧ w < W ∧ HasNaturalAlternatingAction w H) ≤
        K / ((n + 1 : ℕ) : ℝ) ^ k *
          (1 + ∑ m ∈ Finset.range (n + 1), subgroupFamilyRatio m (fun _ => True)) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) //
    5 ≤ w.val ∧ alternatingGroup (Fin w.val) ≤ U}
  let : Fintype T := Fintype.ofFinite _
  let Marked (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T =>
    fixed_natural_alternating_even_polynomial t.2.property.1 t.2.val t.2.property.2 k
  refine ⟨∑ t, K t, Finset.sum_nonneg (fun t _ => hK t), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn he
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ w, 5 ≤ w ∧ w < W ∧ HasNaturalAlternatingAction w H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // Marked t H}
  have hmark (H : Src) : ∃ t : T, Marked t H.val := by
    obtain ⟨w, hw, hW, U, hU, u, hu⟩ := H.property
    exact ⟨⟨⟨w, hW⟩, ⟨U, hw, hU⟩⟩, u, hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose, H.val, (hmark H).choose_spec⟩
  have hinj : Function.Injective mark := by
    intro H J h
    exact Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hinj
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t he)).trans_eq
  rw [← Finset.sum_mul, ← Finset.sum_div]
  rfl

end Erdos1162

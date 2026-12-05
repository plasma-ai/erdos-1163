module

public import Erdos1162.GreedyPeeling
public import Erdos1162.SupportedSubgroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Group.Subgroup.Finite

/-! Densities of labels and density orders.

For a subgroup `H` of a product of groups `F i` and natural weights `w`, the density of a label
`i` in a set `U` of labels is `δ_i(U) = log₂ |Λ^H_i(U)| / w i`. In finite groups it grows with
`U` at a label of positive weight. A density order of `H ≤ ∏_{i < t} F i` is a permutation `σ`
of `Fin t` such that every `σ k` has the largest density in `σ[k+1] = {σ 0, …, σ k}`, measured
in that set; its density sequence is `c_k = δ_{σ k}(σ[k+1])`. The reverse of a greedy peeling of
all labels for the density score is a density order, so every subgroup has one. Along a density
order with positive weights the density sequence is nondecreasing and nonnegative, it bounds
`log₂ |Λ^H_{σ j}(σ[k+1])| ≤ c_k w (σ j)` for `j ≤ k` with equality at `j = k`, and it is at most
every `κ` with `log₂ |F i| ≤ κ w i` for all `i`. -/

@[expose] public section

namespace Erdos1162

open Subgroup

section Density

variable {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)]

/-- The density `δ_i(U) = log₂ |Λ^H_i(U)| / w i` of the label `i` in the set `U`, for a
subgroup `H ≤ ∏ i, F i` and weights `w`; it is `0` at a label of weight `0`. -/
noncomputable def density (H : Subgroup (∀ i, F i)) (w : ι → ℕ) (i : ι) (U : Set ι) : ℝ :=
  Real.logb 2 (Nat.card (imageOver H i U)) / w i

/-- Densities are nonnegative. -/
theorem density_nonneg (H : Subgroup (∀ i, F i)) (w : ι → ℕ) (i : ι) (U : Set ι) :
    0 ≤ density H w i U := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos (Nat.card (imageOver H i U)) with h | h
  · rw [h, Nat.cast_zero, Real.logb_zero]
  · exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr h)

/-- In finite groups, the density of a label of positive weight grows with the set:
`δ_i(U) ≤ δ_i(U')` whenever `U ⊆ U'`. -/
theorem density_mono [∀ i, Finite (F i)] (H : Subgroup (∀ i, F i)) (w : ι → ℕ) {i : ι}
    (hw : 0 < w i) : Monotone (density H w i) := by
  intro U U' hU
  rw [density, density, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hw)]
  exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (card_le_of_le (imageOver_mono H i hU)))

/-- At a label of positive weight, `log₂ |Λ^H_i(U)| = δ_i(U) · w i`. -/
theorem logb_card_imageOver_eq_density_mul (H : Subgroup (∀ i, F i)) (w : ι → ℕ) {i : ι}
    (hw : 0 < w i) (U : Set ι) :
    Real.logb 2 (Nat.card (imageOver H i U)) = density H w i U * w i := by
  rw [density, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hw.ne')]

/-- In finite groups, if a label of positive weight has `log₂ |F i| ≤ κ · w i`, then its
density in every set is at most `κ`. -/
theorem density_le [∀ i, Finite (F i)] (H : Subgroup (∀ i, F i)) (w : ι → ℕ) {i : ι}
    (hw : 0 < w i) {κ : ℝ} (hκ : Real.logb 2 (Nat.card (F i)) ≤ κ * w i) (U : Set ι) :
    density H w i U ≤ κ := by
  rw [density, div_le_iff₀ (Nat.cast_pos.mpr hw)]
  exact (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (card_le_card_group _))).trans hκ

end Density

variable {t : ℕ} {F : Fin t → Type*} [∀ i, Group (F i)]

/-- A density order of `H ≤ ∏ i, F i` for the weights `w`: a permutation `σ` of `Fin t` such
that for every `k` the label `σ k` has the largest density in `P_k = σ[k+1] = {σ 0, …, σ k}`,
measured in `P_k`. -/
def IsDensityOrder (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) (σ : Equiv.Perm (Fin t)) : Prop :=
  ∀ k : Fin t, ∀ j ∈ σ '' {i | (i : ℕ) < k + 1},
    density H w j (σ '' {i | (i : ℕ) < k + 1}) ≤ density H w (σ k) (σ '' {i | (i : ℕ) < k + 1})

/-- The density sequence `c_k = δ_{σ k}(σ[k+1])` of a permutation `σ` of `Fin t`, where
`σ[k+1] = {σ 0, …, σ k}`. -/
noncomputable def densitySequence (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ)
    (σ : Equiv.Perm (Fin t)) (k : Fin t) : ℝ :=
  density H w (σ k) (σ '' {i | (i : ℕ) < k + 1})

/-- The entries of `(List.ofFn σ).reverse` from position `t - 1 - k` on are `σ 0, …, σ k`. -/
private theorem coe_toFinset_drop_reverse_ofFn (σ : Equiv.Perm (Fin t)) (k : Fin t) :
    ((((List.ofFn σ).reverse.drop (t - 1 - k)).toFinset : Finset (Fin t)) : Set (Fin t)) =
      σ '' {i | (i : ℕ) < k + 1} := by
  ext x
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_drop_iff_getElem, List.getElem_reverse,
    List.getElem_ofFn, List.length_reverse, List.length_ofFn, Set.mem_image, Set.mem_ofPred_eq]
  have hk := k.2
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, by simp only; omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have := i.2
    refine ⟨k - i, by omega, congrArg σ (Fin.ext ?_)⟩
    simp only
    omega

/-- The entry of `(List.ofFn σ).reverse` at position `t - 1 - k` is `σ k`. -/
private theorem getElem_reverse_ofFn (σ : Equiv.Perm (Fin t)) (k : Fin t)
    (h : t - 1 - (k : ℕ) < (List.ofFn σ).reverse.length) :
    (List.ofFn σ).reverse[t - 1 - (k : ℕ)] = σ k := by
  have hk := k.2
  rw [List.getElem_reverse, List.getElem_ofFn]
  exact congrArg σ (Fin.ext (by simp only [List.length_ofFn]; omega))

/-- The reverse of a greedy peeling of all labels for the density score is a density order: if
`[σ 0, …, σ (t - 1)]` is the reverse of a greedy peeling of `Fin t` for the score
`(i, T) ↦ δ_i(T)`, then `σ` is a density order. This holds for all weights. -/
theorem isDensityOrder_of_isGreedyPeeling {H : Subgroup (∀ i, F i)} {w : Fin t → ℕ}
    {l : List (Fin t)}
    (hl : IsGreedyPeeling (fun i (T : Finset (Fin t)) => density H w i T) Finset.univ l)
    {σ : Equiv.Perm (Fin t)} (hσ : List.ofFn σ = l.reverse) : IsDensityOrder H w σ := by
  have hl' : IsGreedyPeeling (fun i (T : Finset (Fin t)) => density H w i T) Finset.univ
      (List.ofFn σ).reverse := by
    rw [hσ, List.reverse_reverse]
    exact hl
  intro k j hj
  have hk : t - 1 - (k : ℕ) < (List.ofFn σ).reverse.length := by
    have := k.2
    rw [List.length_reverse, List.length_ofFn]
    omega
  have hset := coe_toFinset_drop_reverse_ofFn σ k
  have h := hl'.score_le hk (b := j) (by rw [← Finset.mem_coe, hset]; exact hj)
  rwa [hset, getElem_reverse_ofFn σ k hk] at h

/-- Every subgroup has a density order, for all weights. -/
theorem exists_isDensityOrder (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    ∃ σ, IsDensityOrder H w σ := by
  obtain ⟨l, hl⟩ :=
    exists_isGreedyPeeling (fun i (T : Finset (Fin t)) => density H w i T) Finset.univ
  obtain ⟨σ, hσ⟩ := hl.exists_perm_ofFn_eq_reverse
  exact ⟨σ, isDensityOrder_of_isGreedyPeeling hl hσ⟩

/-- In finite groups with positive weights, the density sequence of a density order is
nondecreasing. -/
theorem IsDensityOrder.monotone_densitySequence [∀ i, Finite (F i)]
    {H : Subgroup (∀ i, F i)} {w : Fin t → ℕ} {σ : Equiv.Perm (Fin t)}
    (hσ : IsDensityOrder H w σ) (hw : ∀ i, 0 < w i) : Monotone (densitySequence H w σ) := by
  intro k k' hkk'
  have hsub : σ '' {i | (i : ℕ) < k + 1} ⊆ σ '' {i | (i : ℕ) < k' + 1} :=
    Set.image_mono fun i (hi : (i : ℕ) < k + 1) =>
      show (i : ℕ) < k' + 1 from lt_of_lt_of_le hi (Nat.succ_le_succ (Fin.le_def.mp hkk'))
  calc densitySequence H w σ k ≤ density H w (σ k) (σ '' {i | (i : ℕ) < k' + 1}) :=
        density_mono H w (hw (σ k)) hsub
    _ ≤ densitySequence H w σ k' := hσ k' (σ k) (hsub ⟨k, Nat.lt_succ_self _, rfl⟩)

/-- The density sequence is nonnegative. -/
theorem densitySequence_nonneg (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ)
    (σ : Equiv.Perm (Fin t)) (k : Fin t) : 0 ≤ densitySequence H w σ k :=
  density_nonneg H w _ _

/-- Along a density order with positive weights,
`log₂ |Λ^H_{σ j}(σ[k+1])| ≤ c_k · w (σ j)` for `j ≤ k`. -/
theorem IsDensityOrder.logb_card_imageOver_le_densitySequence_mul {H : Subgroup (∀ i, F i)}
    {w : Fin t → ℕ} {σ : Equiv.Perm (Fin t)} (hσ : IsDensityOrder H w σ) (hw : ∀ i, 0 < w i)
    {j k : Fin t} (hjk : j ≤ k) :
    Real.logb 2 (Nat.card (imageOver H (σ j) (σ '' {i | (i : ℕ) < k + 1}))) ≤
      densitySequence H w σ k * w (σ j) := by
  rw [logb_card_imageOver_eq_density_mul H w (hw (σ j))]
  exact mul_le_mul_of_nonneg_right
    (hσ k (σ j) ⟨j, Nat.lt_succ_of_le (Fin.le_def.mp hjk), rfl⟩) (Nat.cast_nonneg _)

/-- With positive weights, `log₂ |Λ^H_{σ k}(σ[k+1])| = c_k · w (σ k)` for every permutation
`σ`. -/
theorem logb_card_imageOver_eq_densitySequence_mul (H : Subgroup (∀ i, F i)) {w : Fin t → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin t)) (k : Fin t) :
    Real.logb 2 (Nat.card (imageOver H (σ k) (σ '' {i | (i : ℕ) < k + 1}))) =
      densitySequence H w σ k * w (σ k) :=
  logb_card_imageOver_eq_density_mul H w (hw (σ k)) _

/-- In finite groups with positive weights, if `log₂ |F i| ≤ κ · w i` for every `i`, then
`c_k ≤ κ` for every permutation `σ` and every `k`. -/
theorem densitySequence_le [∀ i, Finite (F i)] (H : Subgroup (∀ i, F i)) {w : Fin t → ℕ}
    (hw : ∀ i, 0 < w i) {κ : ℝ} (hκ : ∀ i, Real.logb 2 (Nat.card (F i)) ≤ κ * w i)
    (σ : Equiv.Perm (Fin t)) (k : Fin t) : densitySequence H w σ k ≤ κ :=
  density_le H w (hw (σ k)) (hκ (σ k)) _

end Erdos1162

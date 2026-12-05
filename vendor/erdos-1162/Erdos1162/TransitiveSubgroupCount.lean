module

public import Erdos1162.BoundedRankSubgroups
public import Erdos1162.SubquadraticExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Transitive subgroups of large rank

`𝒯_n` is the set of transitive subgroups of `S_n` and `t(n) = ⌊√n⌋` is the rank cutoff.
The transitive subgroups of rank at most `t(n)` number at most `(n!) ^ t(n)`, which is at
most `2 ^ (ε * n ^ 2)` for large `n`. So `|𝒯_n|` has subquadratic exponent exactly when the
number of transitive subgroups of rank greater than `t(n)` has.
-/

@[expose] public section

open Equiv Filter MulAction

namespace Erdos1162

/-- The set `𝒯_n` of transitive subgroups of `S_n`: the subgroups `H` such that for all points
`x y` of `[n]` some `h ∈ H` sends `x` to `y`. -/
def transitiveSubgroups (n : ℕ) : Set (Subgroup (Perm (Fin n))) :=
  {H | IsPretransitive H (Fin n)}

/-- A subgroup of `S_n` lies in `𝒯_n` exactly when it acts transitively on `[n]`. -/
@[simp]
theorem mem_transitiveSubgroups {n : ℕ} {H : Subgroup (Perm (Fin n))} :
    H ∈ transitiveSubgroups n ↔ IsPretransitive H (Fin n) :=
  Iff.rfl

/-- `𝒯_0` has at most one element. -/
theorem subsingleton_transitiveSubgroups_zero : (transitiveSubgroups 0).Subsingleton :=
  fun H _ K _ => H.eq_bot_of_subsingleton.trans K.eq_bot_of_subsingleton.symm

/-- `𝒯_0` has at most one element, as a count. -/
theorem card_transitiveSubgroups_zero_le_one : Nat.card (transitiveSubgroups 0) ≤ 1 :=
  have : Subsingleton (transitiveSubgroups 0) := subsingleton_transitiveSubgroups_zero.coe_sort
  Finite.card_le_one_iff_subsingleton.mpr this

/-- The rank cutoff `t(n) = ⌊√n⌋`. -/
def rankCutoff (n : ℕ) : ℕ :=
  Nat.sqrt n

/-- For every `ε > 0`, `(n!) ^ t(n) ≤ 2 ^ (ε * n ^ 2)` for all sufficiently large `n`. -/
theorem eventually_factorial_pow_rankCutoff_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n.factorial : ℝ) ^ rankCutoff n ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := by
  have hc : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos one_lt_two)
  have hlog : ∀ᶠ n : ℕ in atTop,
      ‖Real.log n‖ ≤ ε * Real.log 2 * ‖(n : ℝ) ^ (1 / (2 : ℝ))‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num)).bound hc)
  filter_upwards [hlog, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_of_nonneg hlog0, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  have ht : (rankCutoff n : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  calc
    (n.factorial : ℝ) ^ rankCutoff n ≤ ((n : ℝ) ^ n) ^ rankCutoff n := by
      gcongr
      exact_mod_cast Nat.factorial_le_pow n
    _ = Real.exp (Real.log n * ((n * rankCutoff n : ℕ) : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hn0]
    _ ≤ Real.exp (Real.log 2 * (ε * (n : ℝ) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      calc
        Real.log n * (n * rankCutoff n) ≤ (ε * Real.log 2 * Real.sqrt n) * (n * Real.sqrt n) := by
          gcongr
        _ = ε * Real.log 2 * n * (Real.sqrt n * Real.sqrt n) := by ring
        _ = Real.log 2 * (ε * (n : ℝ) ^ 2) := by
          rw [Real.mul_self_sqrt hn0.le]
          ring
    _ = (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := (Real.rpow_def_of_pos two_pos _).symm

/-- `|𝒯_n| ≤ (n!) ^ t(n) + #{H ∈ 𝒯_n : rk H > t(n)}`, because the transitive subgroups of rank
at most `t(n)` number at most `(n!) ^ t(n)`. -/
private theorem card_transitiveSubgroups_le (n : ℕ) :
    Nat.card (transitiveSubgroups n) ≤ n.factorial ^ rankCutoff n +
      Nat.card {H : transitiveSubgroups n // rankCutoff n < Group.rank H.1} := by
  classical
  let few (H : transitiveSubgroups n) : Prop := Group.rank H.1 ≤ rankCutoff n
  rw [← Nat.card_congr (Equiv.sumCompl few), Nat.card_sum]
  gcongr
  · calc
      Nat.card {H // few H} ≤
          Nat.card {H : Subgroup (Perm (Fin n)) // Group.rank H ≤ rankCutoff n} :=
        Nat.card_le_card_of_injective (fun H => ⟨H.1.1, H.2⟩)
          (fun H K h => by
            have h' := congrArg Subtype.val h
            exact Subtype.ext (Subtype.ext h'))
      _ ≤ Nat.card (Perm (Fin n)) ^ rankCutoff n := card_subgroup_rank_le_le_pow _ _
      _ = n.factorial ^ rankCutoff n := by rw [Nat.card_perm, Nat.card_fin]
  · exact (Nat.card_congr (Equiv.subtypeEquivRight fun H => not_le)).le

/-- The number of transitive subgroups of `S_n` has subquadratic exponent if and only if the
number of transitive subgroups of `S_n` of rank greater than `t(n)` has. -/
theorem hasSubquadraticExponent_card_transitiveSubgroups_iff :
    HasSubquadraticExponent (fun n => Nat.card (transitiveSubgroups n)) ↔
      HasSubquadraticExponent
        (fun n => Nat.card {H : transitiveSubgroups n // rankCutoff n < Group.rank H.1}) := by
  constructor
  · intro h ε hε
    obtain ⟨B, hB, hb⟩ := h ε hε
    refine ⟨B, hB, fun n => le_trans ?_ (hb n)⟩
    exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
  · intro h
    apply hasSubquadraticExponent_of_eventually_le
    intro ε hε
    obtain ⟨B, hB, hb⟩ := h (ε / 2) (half_pos hε)
    have hc : 0 < Real.log 2 * (ε / 2) := mul_pos (Real.log_pos one_lt_two) (half_pos hε)
    have hlarge : ∀ᶠ n : ℕ in atTop, 1 + B ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := by
      filter_upwards [eventually_ge_atTop ⌈B / (Real.log 2 * (ε / 2))⌉₊] with n hn
      have hBn : B ≤ n * (Real.log 2 * (ε / 2)) := (div_le_iff₀ hc).mp (Nat.ceil_le.mp hn)
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      have hmono : n * (Real.log 2 * (ε / 2)) ≤ Real.log 2 * (ε / 2 * (n : ℝ) ^ 2) := by
        nlinarith
      rw [Real.rpow_def_of_pos two_pos]
      linarith [Real.add_one_le_exp (Real.log 2 * (ε / 2 * (n : ℝ) ^ 2))]
    filter_upwards [eventually_factorial_pow_rankCutoff_le (half_pos hε), hlarge] with n hf hl
    have hsplit : (Nat.card (transitiveSubgroups n) : ℝ) ≤ (n.factorial : ℝ) ^ rankCutoff n +
        Nat.card {H : transitiveSubgroups n // rankCutoff n < Group.rank H.1} := by
      exact_mod_cast card_transitiveSubgroups_le n
    have hpos : 0 < (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := by positivity
    calc
      (Nat.card (transitiveSubgroups n) : ℝ) ≤ (n.factorial : ℝ) ^ rankCutoff n +
          Nat.card {H : transitiveSubgroups n // rankCutoff n < Group.rank H.1} := hsplit
      _ ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) + B * (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) :=
        add_le_add hf (hb n)
      _ = (1 + B) * (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (ε / 2 * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hl hpos.le
      _ = (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := by
        rw [← Real.rpow_add two_pos]
        ring_nf

end Erdos1162

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite

/-! The centralizer and commutator logarithms.

For a group `Q` and a subgroup `F`, the centralizer logarithm is `z_Q(F) = log₂ |C_Q(F)|` and
the commutator logarithm is `g_Q(F) = log₂ |[F, Q]|`, both real numbers; `|·|` is `Nat.card`,
so an infinite subgroup counts as `0` and has logarithm `0`. At `F = Q` they are the
logarithms of the orders of the centre and of the derived subgroup. For a finite group both
are nonnegative. -/

@[expose] public section

namespace Erdos1162

variable {Q : Type*} [Group Q]

/-- The centralizer logarithm `z_Q(F) = log₂ |C_Q(F)|` of a subgroup `F` of `Q`. -/
noncomputable def centralizerLog (F : Subgroup Q) : ℝ :=
  Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set Q)))

/-- The commutator logarithm `g_Q(F) = log₂ |[F, Q]|` of a subgroup `F` of `Q`. -/
noncomputable def commutatorLog (F : Subgroup Q) : ℝ :=
  Real.logb 2 (Nat.card (⁅F, ⊤⁆ : Subgroup Q))

/-- At `F = Q` the centralizer logarithm is `log₂ |Z(Q)|`. -/
theorem centralizerLog_top :
    centralizerLog (⊤ : Subgroup Q) = Real.logb 2 (Nat.card (Subgroup.center Q)) := by
  rw [centralizerLog, Subgroup.coe_top, Subgroup.centralizer_univ]

/-- At `F = Q` the commutator logarithm is `log₂ |Q'|`. -/
theorem commutatorLog_top :
    commutatorLog (⊤ : Subgroup Q) = Real.logb 2 (Nat.card (commutator Q)) := by
  rw [commutatorLog, commutator_def]

/-- For a finite group the centralizer logarithm is nonnegative. -/
theorem centralizerLog_nonneg [Finite Q] (F : Subgroup Q) : 0 ≤ centralizerLog F :=
  Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Nat.card_pos)

/-- For a finite group the commutator logarithm is nonnegative. -/
theorem commutatorLog_nonneg [Finite Q] (F : Subgroup Q) : 0 ≤ commutatorLog F :=
  Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Nat.card_pos)

/-- For a finite group, `z_Q(F) ≤ k` exactly when `|C_Q(F)| ≤ 2 ^ k`. -/
theorem centralizerLog_le_iff [Finite Q] (F : Subgroup Q) (k : ℕ) :
    centralizerLog F ≤ k ↔ Nat.card (Subgroup.centralizer (F : Set Q)) ≤ 2 ^ k := by
  rw [centralizerLog, Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr Nat.card_pos),
    Real.rpow_natCast]
  norm_cast

/-- For a finite group, `g_Q(F) ≤ k` exactly when `|[F, Q]| ≤ 2 ^ k`. -/
theorem commutatorLog_le_iff [Finite Q] (F : Subgroup Q) (k : ℕ) :
    commutatorLog F ≤ k ↔ Nat.card (⁅F, ⊤⁆ : Subgroup Q) ≤ 2 ^ k := by
  rw [commutatorLog, Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr Nat.card_pos),
    Real.rpow_natCast]
  norm_cast

end Erdos1162

module

public import Erdos1162.SubspaceProduct
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank incidence sum for even critical profiles

Defines the exceptional incidence sum
`Σ(R, t) = ∑_{k=0}^{R} [R k]₂ ∑_{l=1}^{t} [t l]₂ (2^16)^l / 2^(k l)`, where `[R k]₂` counts the
`k`-dimensional subspaces of `𝔽₂^R` (`exceptionalIncidenceSum`). When `t ≤ R/2`, it is at most
`16 · 2^97 (R + 1)` times the number of subspaces of `𝔽₂^R` times `2^(-(R/2 - t))`
(`criticalExceptionalRankSum_le`).
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1162

private theorem middle_rank_exponent_le (R : ℕ) :
    (R:ℝ)^2/4 ≤ (((R-R/2)*(R/2):ℕ):ℝ) + 1/4 := by
  have hR : R = 2*(R/2) + R%2 := by omega
  have hParity : R%2 = 0 ∨ R%2 = 1 := by omega
  push_cast [Nat.cast_sub (Nat.div_le_self R 2)]
  rcases hParity with hEven | hOdd
  · have he : (R:ℝ) = 2*((R/2:ℕ):ℝ) := by
      exact_mod_cast (show R = 2*(R/2) by omega)
    rw [he]
    ring_nf
    linarith
  · have ho : (R:ℝ) = 2*((R/2:ℕ):ℝ) + 1 := by
      exact_mod_cast (show R = 2*(R/2)+1 by omega)
    rw [ho]
    ring_nf
    exact le_rfl

private theorem middle_rank_power_le_subspace_count (R : ℕ) :
    (2:ℝ)^(((R-R/2)*(R/2):ℕ):ℝ) ≤
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) := by
  rw [Real.rpow_natCast]
  have h := pow_le_binaryRankCount R (R/2) (Nat.div_le_self R 2)
  have hc : binaryRankCount R (R/2) ≤ Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact_mod_cast h.trans hc

private theorem sum_half_powers_le_one (t : ℕ) :
    ∑ l ∈ Finset.Icc 1 t, (1/2:ℝ)^l ≤ 1 := by
  have h (t : ℕ) : ∑ l ∈ Finset.range t, (1/2:ℝ)^(l+1) = 1-(1/2:ℝ)^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have he : ∑ l ∈ Finset.Icc 1 t, (1/2:ℝ)^l =
      ∑ l ∈ Finset.range t, (1/2:ℝ)^(l+1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rw [he,h]
  exact sub_le_self _ (by positivity)

private theorem binary_rank_real_le (R k : ℕ) (hk : k ≤ R) :
    (binaryRankCount R k:ℝ) ≤ 4*(2:ℝ)^((k:ℝ)*((R:ℝ)-k)) := by
  have h : (binaryRankCount R k:ℝ) ≤ 4*(2:ℝ)^((R-k)*k) :=
    by exact_mod_cast binaryRankCount_le_four_mul_pow R k
  rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hk, mul_comm ((R:ℝ)-k)] at h
  exact h

private theorem critical_exceptional_rank_term_le (R t k l : ℕ)
    (hk : k ≤ R) (hl : l ≤ t) (hl₁ : 1 ≤ l) (hgap : 0 ≤ (R:ℝ)/2-t) :
    (binaryRankCount R k:ℝ) * ((binaryRankCount t l:ℝ) * ((2:ℝ)^16)^l / (2:ℝ)^(k*l)) ≤
      (16:ℝ)*(2:ℝ)^97 * Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) *
        (2:ℝ)^(-((R:ℝ)/2-t)) * (1/2:ℝ)^l := by
  let d : ℝ := (R:ℝ)/2-t
  let z : ℝ := (((R-R/2)*(R/2):ℕ):ℝ)
  let E : ℝ := (k:ℝ)*((R:ℝ)-k)+(l:ℝ)*((t:ℝ)-l)+(16*(l:ℝ)-(k:ℝ)*l)
  have hG : (2:ℝ)^z ≤ Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) :=
    middle_rank_power_le_subspace_count R
  have hcapacity : ((2:ℝ)^16)^l / (2:ℝ)^(k*l) ≤ (2:ℝ)^(16*(l:ℝ)-(k:ℝ)*l) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
      ← Nat.cast_mul, Real.rpow_natCast]
    rw [show (2:ℝ)^(16:ℝ) = (2:ℝ)^(16:ℕ) by norm_num]
  have hE : E ≤ z+97-d-l := by
    have h₁ : (1:ℝ) ≤ l := by exact_mod_cast hl₁
    have hmid : (R:ℝ)^2/4 ≤ z+1/4 := middle_rank_exponent_le R
    have hexpand : E = (R:ℝ)^2/4 - d*l +
        (16*(l:ℝ)-3/4*(l:ℝ)^2) - ((k:ℝ)-((R:ℝ)-l)/2)^2 := by
      dsimp only [E,d]
      ring
    have hdl : 0 ≤ d*((l:ℝ)-1) := mul_nonneg hgap (sub_nonneg.mpr h₁)
    rw [hexpand]
    nlinarith only [hmid, hdl,
      sq_nonneg ((l:ℝ)-34/3), sq_nonneg ((k:ℝ)-((R:ℝ)-l)/2)]
  calc
    _ = (binaryRankCount R k:ℝ) * (binaryRankCount t l:ℝ) * (((2:ℝ)^16)^l/(2:ℝ)^(k*l)) := by ring
    _ ≤ (4*(2:ℝ)^((k:ℝ)*((R:ℝ)-k)))*(4*(2:ℝ)^((l:ℝ)*((t:ℝ)-l)))*
        (2:ℝ)^(16*(l:ℝ)-(k:ℝ)*l) := by
      exact mul_le_mul (mul_le_mul (binary_rank_real_le R k hk) (binary_rank_real_le t l hl)
        (by positivity) (by positivity)) hcapacity (by positivity) (by positivity)
    _ = 16*(2:ℝ)^E := by
      dsimp only [E]
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ 16*(2:ℝ)^(z+97-d-l) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hE) (by norm_num)
    _ = 16*(2:ℝ)^97*(2:ℝ)^z*(2:ℝ)^(-d)*(1/2:ℝ)^l := by
      rw [sub_eq_add_neg,sub_eq_add_neg,
        Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_add (by norm_num : (0:ℝ)<2),
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
      have hhalf : (2:ℝ)^(-(l:ℝ)) = (1/2:ℝ)^l := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,one_div,inv_pow]
      rw [show (2:ℝ)^(97:ℝ) = (2:ℝ)^(97:ℕ) by norm_num,hhalf]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (by positivity))
        (by positivity)

/-- The exceptional incidence sum
`Σ(R,t) = ∑_{k=0}^{R} [R k]₂ ∑_{l=1}^{t} [t l]₂ (2^16)^l / 2^(k l)`,
where `[R k]₂` is the number of `k`-dimensional subspaces of `𝔽₂^R`. -/
noncomputable def exceptionalIncidenceSum (R t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R+1), (binaryRankCount R k:ℝ) *
    ∑ l ∈ Finset.Icc 1 t, (binaryRankCount t l:ℝ) * ((2:ℝ)^16)^l / (2:ℝ)^(k*l)

/-- The exceptional incidence sum costs one polynomial factor and retains
the full exponential gap (R/2-t). -/
theorem criticalExceptionalRankSum_le (R t : ℕ) (hgap : 0 ≤ (R:ℝ)/2-t) :
    exceptionalIncidenceSum R t ≤
      (16:ℝ)*(2:ℝ)^97*((R:ℝ)+1) *
        Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) * (2:ℝ)^(-((R:ℝ)/2-t)) := by
  let A : ℝ := (16:ℝ)*(2:ℝ)^97 * Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) *
    (2:ℝ)^(-((R:ℝ)/2-t))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold exceptionalIncidenceSum
  simp_rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ Finset.range (R+1), ∑ l ∈ Finset.Icc 1 t, A*(1/2:ℝ)^l := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Finset.mem_Icc.mp hl
      exact critical_exceptional_rank_term_le R t k l (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hl'.2 hl'.1 hgap
    _ ≤ ∑ _k ∈ Finset.range (R+1), A := by
      apply Finset.sum_le_sum
      intro _ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hA (sum_half_powers_le_one t)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, A]
      ring

end Erdos1162

/-- info: 'Erdos1162.criticalExceptionalRankSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.criticalExceptionalRankSum_le

module

public import Erdos1162.LabelledAlternatingBlockCensus
public import Erdos1162.PrimitiveOrderBudget

/-!
# Census step for natural alternating blocks

`natural_alternating_census_step` shows that for every `ε > 0`, eventually in `w`, if the transitive
subgroups of each degree at most `w/2` number at most `T`, then the transitive subgroups of degree
`w` with a natural alternating block number at most `T² 2^(ε w²)`. One alternating layer thus
consumes two menu bounds on smaller degrees, and the arithmetic overhead fits any positive quadratic
exponent.
-/

public section

set_option autoImplicit false

namespace Erdos1162

open Filter
open scoped BigOperators

private theorem alternating_chart_overhead_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop,
      ((((w+1)^4*2*w.factorial*2^(6*w*(Nat.log 2 w+1)^2)):ℕ):ℝ) ≤
        (2:ℝ)^(ε*(w:ℝ)^2) := by
  filter_upwards [primitive_order_block_budget (ε/12) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with w hlog hw
  let l := Nat.log 2 w+1
  have hl : 1 ≤ l := Nat.succ_pos _
  have hwl : w+1 ≤ 2^l := Nat.lt_pow_succ_log_self (by decide) _
  have hfac : w.factorial ≤ 2^(l*w) := by
    rw [pow_mul]
    exact w.factorial_le_pow.trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans hwl) _)
  have hnat : (w+1)^4*2*w.factorial*2^(6*w*l^2) ≤ 2^(12*w*l^2) := by
    calc
      _ ≤ (2^l)^4*2*2^(l*w)*2^(6*w*l^2) := by
        gcongr
      _ = 2^(4*l+1+l*w+6*w*l^2) := by
        rw [← pow_mul]
        have htwo : (2:ℕ) = 2^1 := rfl
        calc
          2^(l*4)*2*2^(l*w)*2^(6*w*l^2) =
              2^(l*4)*2^1*2^(l*w)*2^(6*w*l^2) := by rfl
          _ = _ := by rw [← pow_add,← pow_add,← pow_add]; congr 1; ring
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have h1 : 1 ≤ w*l^2 := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by positivity))
        have h2 : l ≤ w*l^2 := by
          exact (by nlinarith only [Nat.mul_le_mul_left l hl] : l ≤ l^2).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        have h3 : l*w ≤ w*l^2 := by
          have hh := Nat.mul_le_mul_right w (show l ≤ l^2 by
            nlinarith only [Nat.mul_le_mul_left l hl])
          simpa only [Nat.mul_comm _ w] using hh
        nlinarith only [h1,h2,h3]
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hb : (l:ℝ)^2 ≤ (primitiveOrderBudget w:ℝ)*(l:ℝ) := by
    have hp : l^2 ≤ primitiveOrderBudget w := by
      unfold primitiveOrderBudget
      change l^2 ≤ 4*l^2*2^(Nat.log 2 w/2)
      exact (le_mul_of_one_le_left (by positivity) (by decide)).trans
        (le_mul_of_one_le_right (by positivity) (Nat.one_le_pow _ _ (by decide)))
    have h : (l:ℝ)^2 ≤ primitiveOrderBudget w := by exact_mod_cast hp
    exact h.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hl')
  have hb' : (l:ℝ)^2 ≤ (ε/12)*(w:ℝ) := hb.trans (by simpa only [l,Nat.cast_add,Nat.cast_one] using hlog)
  calc
    _ ≤ (2:ℝ)^(12*w*l^2:ℕ) := by exact_mod_cast hnat
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) w)]

private theorem transitive_menu_through_le_of_bounds {n w : ℕ} (hn : n ≤ w) {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ t ≤ n, (Nat.card (transitiveSubgroups t):ℝ) ≤ T) :
    (transitiveMenuThrough n:ℝ) ≤ ((w:ℝ)+1)*T := by
  unfold transitiveMenuThrough
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), T := Finset.sum_le_sum fun t ht =>
      h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    _ = ((n:ℝ)+1)*T := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) hT

/-- A single alternating layer consumes two menu bounds on smaller degrees.
The arithmetic overhead fits any positive quadratic exponent. -/
theorem natural_alternating_census_step {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
      (∀ s ≤ w/2, (Nat.card (transitiveSubgroups s):ℝ) ≤ T) →
      (Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}:ℝ) ≤
        T^2*(2:ℝ)^(ε*(w:ℝ)^2) := by
  filter_upwards [alternating_chart_overhead_eventually hε] with w hcost
  intro T hT ht
  have h₁ : w/5 ≤ w/2 := Nat.div_le_div_left (by decide : 2≤5) (by decide)
  have h₂ : 2*w/5 ≤ w/2 := by
    have h := Nat.div_mul_le_self (2*w) 5
    omega
  have hmenu₁ := transitive_menu_through_le_of_bounds (h₁.trans (Nat.div_le_self ..)) hT
    (fun s hs => ht s (hs.trans h₁))
  have hmenu₂ := transitive_menu_through_le_of_bounds (h₂.trans (Nat.div_le_self ..)) hT
    (fun s hs => ht s (hs.trans h₂))
  let C := ((w:ℝ)+1)^2*2*(w.factorial:ℝ)*(2:ℝ)^(6*w*(Nat.log 2 w+1)^2:ℕ)
  have hb : 0 ≤ C := by dsimp [C]; positivity
  have hcount : (Nat.card {U : transitiveSubgroups w // HasNaturalAlternatingBlock w U.val}:ℝ) ≤
      C*transitiveMenuThrough (w/5)*transitiveMenuThrough (2*w/5) := by
    dsimp only [C]
    exact_mod_cast labelled_alternating_block_census w
  calc
    _ ≤ C*(((w:ℝ)+1)*T)*(((w:ℝ)+1)*T) := hcount.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hmenu₁ hb) hmenu₂ (Nat.cast_nonneg _) (by positivity))
    _ = T^2*(C*((w:ℝ)+1)^2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg T)
      have hc : (((w:ℝ)+1)^4*2*(w.factorial:ℝ)*(2:ℝ)^(6*w*(Nat.log 2 w+1)^2:ℕ)) ≤
          (2:ℝ)^(ε*(w:ℝ)^2) := by exact_mod_cast hcost
      convert hc using 1; dsimp only [C]; ring

end Erdos1162

/-- info: 'Erdos1162.natural_alternating_census_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.natural_alternating_census_step

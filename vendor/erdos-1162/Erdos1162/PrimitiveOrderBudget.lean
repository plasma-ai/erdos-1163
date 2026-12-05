module

public import Erdos1162.LargeSmallOrderDeletion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt

/-!
# Dyadic order budget for primitive groups

`primitiveOrderBudget w = 4(⌊log₂ w⌋+1)²·2^(⌊log₂ w⌋/2)`, with integer halving, is the dyadic budget
for the binary logarithm of the order of a primitive group omitting the natural alternating group,
and `BlockOrderLogSublinear q` asks that `q r·(⌊log₂ r⌋+1) ≤ εr` eventually for every `ε > 0`. The
budget and its multiples satisfy this (`primitive_order_block_budget`,
`primitive_order_block_budget_mul`), Babai's square-root degree exponent fits four times the budget
(`babai_power_le_primitive_order_budget`), and every such exponent eventually fits
`largeOrbitOrderCutoff` (`exponent_le_largeOrbitOrderCutoff`).
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Erdos1162

/-- A dyadic upper bound for the binary logarithm of the order of a
primitive group omitting the natural alternating group. -/
def primitiveOrderBudget (w : ℕ) : ℕ :=
  4*(Nat.log 2 w+1)^2*2^(Nat.log 2 w/2)

/-- The order exponent fits the subquadratic labelled census on block fibres. -/
def BlockOrderLogSublinear (q : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, (q r:ℝ)*(Nat.log 2 r+1) ≤ ε*r

private theorem eventually_succ_pow_le_two_pow (D k : ℕ) :
    ∀ᶠ j : ℕ in atTop, D*(j+1)^k ≤ 2^j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1:ℝ)<2)).eventually_lt_const
      (show (0:ℝ)<1/(2^k*((D:ℝ)+1)) by positivity))
  filter_upwards [eventually_ge_atTop (max N 1)] with j hj
  have h := hN j ((le_max_left ..).trans hj)
  change (j:ℝ)^k / 2^j < 1/(2^k*((D:ℝ)+1)) at h
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^j) (by positivity)).mp h
  have hR : (2:ℝ)^k*((D:ℝ)+1)*(j:ℝ)^k ≤ 2^j := by linarith
  have hNat : 2^k*(D+1)*j^k ≤ 2^j := by exact_mod_cast hR
  have hj₁ : j+1 ≤ 2*j := by have := (le_max_right N 1).trans hj; omega
  calc
    _ ≤ D*(2*j)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj₁ _)
    _ = 2^k*D*j^k := by rw [mul_pow]; ring
    _ ≤ 2^k*(D+1)*j^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ D))
    _ ≤ _ := hNat

private theorem tendsto_binary_log : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (2^N : ℕ)] with w hw
  exact Nat.le_log_of_pow_le (by decide) hw

private theorem tendsto_half_binary_log : Tendsto (fun w : ℕ => Nat.log 2 w / 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (2^(2*N) : ℕ)] with w hw
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hw
  omega

/-- A fixed polynomial in the binary logarithm may appear in the exponent
of the degree and still fit the local small-order cutoff. -/
theorem quasipolynomial_le_largeOrbitOrderCutoff (D k : ℕ) :
    ∀ᶠ w : ℕ in atTop, w^(D*(Nat.log 2 w+1)^k) ≤ largeOrbitOrderCutoff w := by
  filter_upwards [tendsto_binary_log.eventually (eventually_succ_pow_le_two_pow (1024*D) (k+2)),
    eventually_ge_atTop 1] with w hw hpos
  let l := Nat.log 2 w+1
  have h₀ : w ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide) w).le
  apply (Nat.pow_le_pow_left h₀ _).trans
  rw [← pow_mul]
  unfold largeOrbitOrderCutoff
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by change 0 < 1024*l; positivity)).mpr
  calc
    _ = (1024*D)*l^(k+2) := by change l*(D*l^k)*(1024*l) = _; rw [pow_add,pow_two]; ring
    _ ≤ 2^(Nat.log 2 w) := hw
    _ ≤ w := Nat.pow_log_le_self 2 (by omega)

/-- An order with logarithm bounded by a square root of the degree times
a fixed logarithmic polynomial fits the same cutoff. The square root
is rounded in dyadic coordinates. -/
theorem dyadic_sqrt_log_order_le_largeOrbitOrderCutoff (D k : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      2^(D*(Nat.log 2 w+1)^k*2^(Nat.log 2 w/2)) ≤ largeOrbitOrderCutoff w := by
  filter_upwards [tendsto_half_binary_log.eventually
    (eventually_succ_pow_le_two_pow (1024*D*2^(k+1)) (k+1)),
    eventually_ge_atTop 1] with w hw hpos
  let l := Nat.log 2 w
  let t := l/2
  have hlen : l+1 ≤ 2*(t+1) := by dsimp [t]; omega
  have hpoly : 1024*D*(l+1)^(k+1) ≤ 2^t := by
    calc
      _ ≤ 1024*D*(2*(t+1))^(k+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)
      _ = (1024*D*2^(k+1))*(t+1)^(k+1) := by rw [mul_pow]; ring
      _ ≤ 2^t := hw
  unfold largeOrbitOrderCutoff
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*(l+1))).mpr
  calc
    _ = (1024*D*(l+1)^(k+1))*2^t := by
      change D*(l+1)^k*2^t*(1024*(l+1)) = _
      rw [pow_succ]
      ring
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _ hpoly
    _ = 2^(t+t) := (pow_add _ _ _).symm
    _ ≤ 2^l := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
    _ ≤ w := Nat.pow_log_le_self 2 (by omega)

theorem primitive_order_block_budget : BlockOrderLogSublinear primitiveOrderBudget := by
  intro ε hε
  let D := ⌈(1:ℝ)/ε⌉₊
  have hD : (1:ℝ)/ε ≤ D := Nat.le_ceil _
  filter_upwards [dyadic_sqrt_log_order_le_largeOrbitOrderCutoff (4*D) 2] with w hw
  let l := Nat.log 2 w+1
  change 2^((4*D)*l^2*2^(Nat.log 2 w/2)) ≤ 2^(w/(1024*l)) at hw
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw
  have hcost : D*primitiveOrderBudget w*l ≤ w := by
    calc
      _ ≤ (4*D)*l^2*2^(Nat.log 2 w/2)*(1024*l) := by
        have hnorm : D*primitiveOrderBudget w*l = ((4*D)*l^2*2^(Nat.log 2 w/2))*l := by
          unfold primitiveOrderBudget
          change D*(4*l^2*2^(Nat.log 2 w/2))*l = _
          ring
        rw [hnorm]
        apply Nat.mul_le_mul_left
        exact le_mul_of_one_le_left (by positivity) (by decide)
      _ ≤ w := (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*l)).mp hh
  have hreal : (D:ℝ)*((primitiveOrderBudget w:ℝ)*(l:ℝ)) ≤ w := by
    have hn : D*(primitiveOrderBudget w*l) ≤ w := by rwa [← Nat.mul_assoc]
    exact_mod_cast hn
  have he := (mul_le_mul_of_nonneg_right hD
    (show 0 ≤ (primitiveOrderBudget w:ℝ)*(l:ℝ) by positivity)).trans hreal
  rw [div_mul_eq_mul_div,one_mul] at he
  simpa only [l,Nat.cast_add,Nat.cast_one,mul_comm (w:ℝ) ε] using (div_le_iff₀ hε).mp he

theorem primitive_order_block_budget_mul (C : ℕ) :
    BlockOrderLogSublinear (fun r => (C+1)*primitiveOrderBudget r) := by
  intro ε hε
  have hC : 0 < (C:ℝ)+1 := by positivity
  filter_upwards [primitive_order_block_budget (ε/((C:ℝ)+1)) (div_pos hε hC)] with r hr
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  calc
    _ ≤ ((C:ℝ)+1)*(ε/((C:ℝ)+1)*r) := mul_le_mul_of_nonneg_left hr hC.le
    _ = ε*r := by field_simp

/-- Babai's square-root degree exponent fits four times the binary
primitive order budget, with the square root rounded in dyadic coordinates. -/
theorem babai_power_le_primitive_order_budget (n : ℕ) :
    n^(8*(Nat.sqrt (n-1)+1)*(Nat.log 2 n+1)) ≤ 2^((3+1)*primitiveOrderBudget n) := by
  let l := Nat.log 2 n+1
  let t := Nat.log 2 n/2
  let s := Nat.sqrt (n-1)+1
  have hn : n < 2^l := Nat.lt_pow_succ_log_self (by decide) n
  have ht : l ≤ (t+1)*2 := by dsimp [l,t]; omega
  have hs : s ≤ 2^(t+1) := by
    change Nat.sqrt (n-1)+1 ≤ 2^(t+1)
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.mpr
    calc
      n-1 ≤ n := Nat.sub_le _ _
      _ < 2^l := hn
      _ ≤ (2^(t+1))^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) ht
  change n^(8*s*l) ≤ 2^((3+1)*(4*l^2*2^t))
  apply (Nat.pow_le_pow_left hn.le _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    l*(8*s*l) ≤ l*(8*2^(t+1)*l) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))
    _ = (3+1)*(4*l^2*2^t) := by rw [pow_succ]; ring

/-- The same power meets the eventual local order deletion cutoff. -/
theorem babai_power_le_orbit_order_cutoff :
    ∀ᶠ n : ℕ in atTop,
      n^(8*(Nat.sqrt (n-1)+1)*(Nat.log 2 n+1)) ≤ largeOrbitOrderCutoff n := by
  filter_upwards [dyadic_sqrt_log_order_le_largeOrbitOrderCutoff 16 2] with n hn
  apply (babai_power_le_primitive_order_budget n).trans
  convert hn using 2
  unfold primitiveOrderBudget
  ring

/-- Any exponent meeting the logarithmic block budget fits the cutoff for
small-order local deletion at every sufficiently large degree. -/
theorem exponent_le_largeOrbitOrderCutoff {q : ℕ → ℕ}
    (hq : BlockOrderLogSublinear q) :
    ∀ᶠ w : ℕ in atTop, 2^(q w) ≤ largeOrbitOrderCutoff w := by
  filter_upwards [hq (1/1024) (by norm_num)] with w hw
  unfold largeOrbitOrderCutoff
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  have he : (1024:ℝ)*((q w:ℝ)*(Nat.log 2 w+1)) ≤ w := by linarith only [hw]
  have hr : ((q w*(1024*(Nat.log 2 w+1)):ℕ):ℝ) ≤ w := by
    push_cast
    nlinarith only [he]
  exact_mod_cast hr

end Erdos1162

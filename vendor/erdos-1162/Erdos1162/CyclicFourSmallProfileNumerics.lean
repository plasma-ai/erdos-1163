module

public import Erdos1162.SubspaceProduct
import all Erdos1162.MixedPacketEvenRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overhead of small cyclic-four profiles

For every `k` and all sufficiently large `n`, `eventually_cyclicFour_small_profile_overhead_le`
bounds `(n + 1)³ (2(n + 1))^(2a + 1) |Sub(𝔽₂^a)| 2^(92 - n/4)` by `1/(n + 1)^k`, uniformly for all
packet sizes `a < 64 (Nat.log 2 n + 1)`. Here `|Sub(𝔽₂^a)|` counts the binary subspaces in dimension
`a`.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace Erdos1162

/-- The profile and marking costs for logarithmically many cyclic four-point
orbits are absorbed by the gain from losing one binary rank. -/
theorem eventually_cyclicFour_small_profile_overhead_le (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a < 64*(Nat.log 2 n+1) →
      ((n:ℝ)+1)^3 * (2*((n:ℝ)+1))^(2*a+1) *
          (Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)):ℝ) * (2:ℝ)^(92-(n:ℝ)/4) ≤
        1/((n+1:ℕ):ℝ)^k := by
  filter_upwards [eventually_mixed_packet_log_square (4*(k+1450))] with n hn
  intro a ha
  let l := Nat.log 2 n+1
  let x : ℝ := (n:ℝ)+1
  let G : ℝ := Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2))
  have hlog : (4:ℝ)*((k:ℝ)+1450)*(l:ℝ)^2 ≤ n := by exact_mod_cast hn
  have ha' : (a:ℝ) ≤ 64*(l:ℝ) := by exact_mod_cast ha.le
  have hl : (1:ℝ) ≤ l := by exact_mod_cast (Nat.succ_pos (Nat.log 2 n))
  have hlsq : (l:ℝ) ≤ (l:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg (α := ℝ) l)]
  have hx : x ≤ (2:ℝ)^l := by
    have h : n+1 ≤ 2^l := Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) n)
    dsimp only [x]
    exact_mod_cast h
  have h2x : 2*x ≤ (2:ℝ)^(l+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have hpow : x^(k+3) ≤ (2:ℝ)^((l:ℝ)*((k:ℝ)+3)) := by
    have h := pow_le_pow_left₀ (show 0 ≤ x by dsimp [x]; positivity) hx (k+3)
    have hcast : ((k+3:ℕ):ℝ) = (k:ℝ)+3 := by norm_num
    rw [← pow_mul, ← Real.rpow_natCast (2:ℝ) (l*(k+3)), Nat.cast_mul, hcast] at h
    exact h
  have h2pow : (2*x)^(2*a+1) ≤ (2:ℝ)^(((l:ℝ)+1)*(2*(a:ℝ)+1)) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 2*x by dsimp [x]; positivity) h2x (2*a+1)
    rw [← pow_mul, ← Real.rpow_natCast (2:ℝ) ((l+1)*(2*a+1)), Nat.cast_mul] at h
    push_cast at h
    exact h
  have hG : G ≤ (2:ℝ)^((a:ℝ)+2+(a:ℝ)^2/4) := by
    have ha2 : (a:ℝ)+1 ≤ (2:ℝ)^a := by exact_mod_cast Nat.succ_le_of_lt a.lt_two_pow_self
    apply (card_binarySubspace_le_quadratic a).trans
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast,
      show (2:ℝ)^(2:ℝ) = 4 by norm_num, mul_comm ((2:ℝ)^a) 4]
    exact mul_le_mul_of_nonneg_left ha2 (by norm_num)
  let E : ℝ := (l:ℝ)*((k:ℝ)+3)+((l:ℝ)+1)*(2*(a:ℝ)+1)+
    ((a:ℝ)+2+(a:ℝ)^2/4)+(92-(n:ℝ)/4)
  have hE : E ≤ 0 := by
    have hk := mul_le_mul_of_nonneg_right hlsq (show 0 ≤ (k:ℝ)+3 by positivity)
    have hm : ((l:ℝ)+1)*(2*(a:ℝ)+1) ≤ 258*(l:ℝ)^2 := by
      calc
        _ ≤ (2*(l:ℝ))*(129*(l:ℝ)) :=
          mul_le_mul (by linarith only [hl]) (by linarith only [hl,ha'])
            (by positivity) (by positivity)
        _ = _ := by ring
    have hasq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a) ha' 2
    have hc : (a:ℝ)+94 ≤ 158*(l:ℝ)^2 := by linarith only [ha',hl,hlsq]
    dsimp only [E]
    nlinarith only [hlog,hk,hm,hasq,hc,sq_nonneg (l:ℝ)]
  rw [Nat.cast_succ]
  apply (le_div_iff₀ (by positivity : 0 < x^k)).mpr
  change x^3*(2*x)^(2*a+1)*G*(2:ℝ)^(92-(n:ℝ)/4)*x^k ≤ 1
  calc
    _ = x^(k+3)*(2*x)^(2*a+1)*G*(2:ℝ)^(92-(n:ℝ)/4) := by
      rw [pow_add]
      ring
    _ ≤ (2:ℝ)^((l:ℝ)*((k:ℝ)+3)) * (2:ℝ)^(((l:ℝ)+1)*(2*(a:ℝ)+1)) *
        (2:ℝ)^((a:ℝ)+2+(a:ℝ)^2/4) * (2:ℝ)^(92-(n:ℝ)/4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul hpow h2pow (by dsimp [x]; positivity) (by positivity)) hG
        (by dsimp [G]; positivity) (by positivity)
    _ = (2:ℝ)^E := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2),
        ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hE

end Erdos1162

/-- info: 'Erdos1162.eventually_cyclicFour_small_profile_overhead_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.eventually_cyclicFour_small_profile_overhead_le

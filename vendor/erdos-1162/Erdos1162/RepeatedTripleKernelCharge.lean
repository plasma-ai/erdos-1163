module

public import Erdos1162.RepeatedTripleStableKernel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Kernel charge for repeated triples

`repeatedTripleKernelCharge t d` is `(t+1)·3^⌊(t+1)²/4⌋` when `5d ≤ 4t` and `2^t·3^(⌊(t-d)²/4⌋+t)`
otherwise, using the whole ternary kernel for few sign classes and the class defects for many.
`tripleClass_product_le` bounds the product of the class costs for `d` positive class sizes summing
to `t`, and `card_fixed_tripleSignImage_le_charge` bounds the subgroups of the symmetric triple
product over a fixed binary sign image with `d` sign classes by
`repeatedTripleKernelCharge t d · 3^t`.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1162

/-- Use the whole ternary kernel for few sign classes and the sum of the
class defects for many sign classes. -/
def repeatedTripleKernelCharge (t d : ℕ) : ℕ :=
  if 5*d ≤ 4*t then (t+1)*3^((t+1)^2/4) else 2^t*3^((t-d)^2/4+t)

private theorem tripleClass_square_div (s : ℕ) (hs : 1 ≤ s) :
    (s+1)^2/4 = (s-1)^2/4+s := by
  have he : (s+1)^2 = (s-1)^2+4*s := by
    rw [show s+1 = (s-1)+2 by omega, show 4*s = 4*((s-1)+1) by omega]
    ring
  rw [he, Nat.add_div_of_dvd_left (dvd_mul_right 4 s),
    Nat.mul_div_cancel_left s (by decide : 0 < 4)]

/-- Positive class sizes with total t have normalized quadratic defects
whose combined cost is controlled by t minus the number of classes. -/
theorem tripleClass_product_le {t d : ℕ} (s : Fin d → ℕ)
    (hs : ∀ j, 1 ≤ s j) (ht : (∑ j, s j) = t) :
    (∏ j, (s j+1)*3^((s j+1)^2/4)) ≤ 2^t*3^((t-d)^2/4+t) := by
  have hdefect' : (∑ j, (s j-1))+d = t := by
    calc
      _ = ∑ j : Fin d, ((s j-1)+1) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      _ = ∑ j : Fin d, s j := by
        apply Finset.sum_congr rfl
        intro j _
        exact Nat.sub_add_cancel (hs j)
      _ = t := ht
  have hdefect : (∑ j, (s j-1)) = t-d := by omega
  have hsquare : (∑ j, (s j-1)^2) ≤ (t-d)^2 := by
    simpa only [hdefect] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j : Fin d => s j-1) (fun _ _ => Nat.zero_le _)
  have hdivision : (∑ j, (s j-1)^2/4) ≤ (∑ j, (s j-1)^2)/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun _ _ => Nat.div_mul_le_self _ _)
  have hsimp (j : Fin d) : (s j+1)^2/4 = (s j-1)^2/4+s j :=
    tripleClass_square_div (s j) (hs j)
  have hexponent : (∑ j, (s j+1)^2/4) ≤ (t-d)^2/4+t := by
    simp only [hsimp, Finset.sum_add_distrib, ht]
    exact Nat.add_le_add_right (hdivision.trans (Nat.div_le_div_right hsquare)) _
  calc
    _ ≤ ∏ j : Fin d, 2^(s j)*3^((s j+1)^2/4) := by
      apply Finset.prod_le_prod
      intro j _
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = 2^t*3^(∑ j : Fin d, (s j+1)^2/4) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ht]
    _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) hexponent)

/-- Over a fixed binary sign image, retain the Sylow cost and choose the
sharper kernel bound determined by the actual class count. -/
theorem card_fixed_tripleSignImage_le_charge {b t d : ℕ}
    (B : Subgroup (TripleSignProduct b t)) (hB : IsPGroup 2 B)
    (hd : tripleSignClassCount B = d) :
    Nat.card {H : Subgroup (SymmetricTripleProduct b t) // H.map (tripleSignMap b t) = B} ≤
      repeatedTripleKernelCharge t d * 3^t := by
  by_cases hlow : 5*d ≤ 4*t
  · simpa only [repeatedTripleKernelCharge, ite_eq_left hlow] using card_fixed_tripleSignImage_le_full B hB
  · obtain ⟨r, hr⟩ := exists_tripleSignChart B hd
    let s (j : Fin d) := Nat.card {i // r i = j}
    have hs (j : Fin d) : 1 ≤ s j := by
      obtain ⟨i, hi⟩ := hr.1 j
      let : Nonempty {i // r i = j} := ⟨⟨i, hi⟩⟩
      exact Nat.card_pos
    have ht : (∑ j, s j) = t := by
      simpa only [s, Nat.card_sigma, Nat.card_fin] using Nat.card_congr (Equiv.sigmaFiberEquiv r)
    have hprod := tripleClass_product_le s hs ht
    have h := (card_fixed_tripleSignImage_le_product B hB hr).trans (Nat.mul_le_mul_right (3^t) hprod)
    simpa only [repeatedTripleKernelCharge, ite_eq_right hlow] using h

end Erdos1162

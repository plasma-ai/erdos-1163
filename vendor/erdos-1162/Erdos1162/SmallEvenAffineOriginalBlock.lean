module

public import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Sizes of small even affine fibres

`small_even_affine_original_fibre_cases`: an even prime power `r = p^d` with `5 ≤ r < 128` is one of
`8`, `16`, `32` and `64`. These are the even affine fibre sizes below the large-fibre comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- An even affine fibre of size at least five and below the large-fibre
comparison has one of four sizes. -/
theorem small_even_affine_original_fibre_cases {r p d : ℕ} (hp : p.Prime) (hr : r = p^d)
    (hfive : 5 ≤ r) (he : Even r) (hsize : r < 128) : r = 8 ∨ r = 16 ∨ r = 32 ∨ r = 64 := by
  have htwo : 2 = p := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp
    (hr ▸ (even_iff_two_dvd.mp he))
  subst p
  rw [hr] at hsize ⊢
  have hd : d < 7 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hpow
    omega
  rw [hr] at hfive
  interval_cases d <;> norm_num <;> omega

end Erdos1162

module

public import Erdos1163.AlternatingImagePrimeLift
import Mathlib.Tactic.Ring

/-!
# Short prime-order elements from large alternating images

There is a threshold `N` such that, for a subgroup `H` of a permutation group on `X` and a
homomorphism `H → Perm Y` whose range contains `Alt(Y)`, every `p ≥ N` with `2 p ≤ |X|`,
`8 |X| < p ^ 2` and `p ≤ |Y|` yields a prime `ℓ > 2`, some `0 < b < ℓ` with `ℓ b + b ^ 2 < |X|`, and
an element of `H` of order `ℓ` moving exactly `ℓ b` points
(`exists_threshold_short_prime_of_large_alternating_image`).
-/

@[expose] public section

open Equiv

namespace Erdos1163

/-- A large alternating image supplies a smaller-prime element whose support
and quadratic enlargement budget together are below the ambient degree. -/
theorem exists_threshold_short_prime_of_large_alternating_image :
    ∃ N : ℕ, ∀ {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {G : Subgroup (Perm X)} (H : Subgroup G) (f : H →* Perm Y),
      alternatingGroup Y ≤ f.range → ∀ {p : ℕ}, 0 < p → N ≤ p →
      2 * p ≤ Nat.card X → 8 * Nat.card X < p ^ 2 → p ≤ Nat.card Y →
      ∃ ℓ b : ℕ, ℓ.Prime ∧ 2 < ℓ ∧ 0 < b ∧ b < ℓ ∧ ℓ * b + b ^ 2 < Nat.card X ∧
        ∃ a : H, orderOf a = ℓ ∧ (a.val : Perm X).support.card = ℓ * b := by
  obtain ⟨N, hN⟩ := exists_threshold_small_prime_order_of_large_alternating_image
  refine ⟨N, ?_⟩
  intro X Y _ _ _ _ G H f hAlt p hp hNp htwop hdegree hY
  let d := Nat.card X
  let Q := d / p
  have hQ : 2 ≤ Q := (Nat.le_div_iff_mul_le hp).mpr htwop
  have hQmul : Q * p ≤ d := Nat.div_mul_le_self _ _
  have hQlt : 8 * Q < p := by
    by_contra! hle
    exact hdegree.not_ge (calc
      p ^ 2 = p * p := pow_two _
      _ ≤ (8 * Q) * p := Nat.mul_le_mul_right _ hle
      _ = 8 * (Q * p) := Nat.mul_assoc _ _ _
      _ ≤ 8 * d := Nat.mul_le_mul_left _ hQmul)
  let J := H.map G.subtype
  let e := H.equivMapOfInjective G.subtype G.subtype_injective
  let ρ : J →* Perm Y := f.comp e.symm.toMonoidHom
  have hρ : alternatingGroup Y ≤ ρ.range := by
    intro a ha
    obtain ⟨t, ht⟩ := hAlt ha
    refine ⟨e t, ?_⟩
    change f (e.symm (e t)) = a
    rwa [e.symm_apply_apply]
  obtain ⟨ℓ, b, hℓ, hQℓ, hℓQ, hbQ, a, ha, hsupp⟩ := hN (J := J) (hNp.trans hY)
    (hdegree.trans_le (Nat.pow_le_pow_left hY 2)) ρ hρ (Q := Q) hQ
    (Nat.div_le_div_left hY hp) ((by omega : 2 * Q ≤ p).trans hY)
  have hb : 0 < b := by
    by_contra! hzero
    have hz : b = 0 := by omega
    have he : (a : Perm X).support = ∅ := Finset.card_eq_zero.mp (by simpa [hz] using hsupp)
    have haone : a = 1 := Subtype.ext (Perm.support_eq_empty_iff.mp he)
    rw [haone, orderOf_one] at ha
    exact hℓ.ne_one ha.symm
  have hbudget : ℓ * b + b ^ 2 < d := by
    calc
      ℓ * b + b ^ 2 ≤ (2 * Q) * Q + Q ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul hℓQ hbQ) (Nat.pow_le_pow_left hbQ 2)
      _ = (3 * Q) * Q := by ring
      _ < p * Q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ d := by simpa only [Nat.mul_comm] using hQmul
  let t : H := e.symm a
  have ht : orderOf t = ℓ := (orderOf_injective e.symm.toMonoidHom e.symm.injective a).trans ha
  have hta : (t.val : Perm X) = a.val := by
    change (e (e.symm a)).val = a.val
    rw [e.apply_symm_apply]
  exact ⟨ℓ, b, hℓ, hQ.trans_lt hQℓ, hb, hbQ.trans_lt hQℓ, hbudget, t, ht, hta.symm ▸ hsupp⟩

end Erdos1163

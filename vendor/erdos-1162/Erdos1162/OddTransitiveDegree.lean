module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Coset.Card

/-! Faithful actions of groups of odd order on few points.

A nontrivial group of odd order acting faithfully and transitively on a set `Y` acts on at least
three points: some element moves a point, and `|Y|` is the index of a point stabilizer, which
divides the odd group order. A group of odd order acting faithfully on three points embeds in the
symmetric group of order `6`, so its order divides `3` and each of its nontrivial subgroups has
order `3`. Orders are taken with `Nat.card`; an odd order forces the group to be finite. -/

@[expose] public section

namespace Erdos1162

open MulAction

variable {G Y : Type*} [Group G] [MulAction G Y]

/-- A nontrivial group of odd order acting faithfully and transitively on a nonempty set `Y`
acts on at least three points: `3 ≤ |Y|`, with `Nat.card` as the cardinality. -/
theorem three_le_card_of_odd [Nontrivial G] [FaithfulSMul G Y] [IsPretransitive G Y]
    [Nonempty Y] (hG : Odd (Nat.card G)) : 3 ≤ Nat.card Y := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  -- The number of points is the index of a point stabilizer, a divisor of `|G|`.
  have hY : Odd (Nat.card Y) := by
    rw [← index_stabilizer_of_transitive G y]
    exact hG.of_dvd_nat (stabilizer G y).index_dvd_card
  -- Some element moves a point, so there are at least two points.
  have h1 : Nat.card Y ≠ 1 := by
    intro h
    have : Subsingleton Y := (Nat.card_eq_one_iff_unique.mp h).1
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (eq_of_smul_eq_smul fun z : Y => Subsingleton.elim (g • z) ((1 : G) • z))
  obtain ⟨k, hk⟩ := hY
  omega

/-- A group of odd order acting faithfully on a set of three points has order dividing `3`. -/
theorem card_dvd_three_of_odd [FaithfulSMul G Y] (hG : Odd (Nat.card G))
    (hY : Nat.card Y = 3) : Nat.card G ∣ 3 := by
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  -- Faithfulness embeds `G` in the symmetric group on `Y`, of order `3! = 2 * 3`.
  have hinj : Function.Injective (toPermHom G Y) := by
    rw [coe_toPermHom]
    exact toPerm_injective
  have h6 := Subgroup.card_dvd_of_injective (toPermHom G Y) hinj
  rw [Nat.card_perm, hY, show (3 : ℕ).factorial = 2 * 3 from rfl] at h6
  exact hG.coprime_two_right.dvd_of_dvd_mul_left h6

/-- **Odd groups of degree three.** Let `G` be a group of odd order acting faithfully on a set of
three points. Then every nontrivial subgroup of `G` has order `3`. -/
theorem card_subgroup_eq_three_of_odd [FaithfulSMul G Y] (hG : Odd (Nat.card G))
    (hY : Nat.card Y = 3) {H : Subgroup G} (hH : H ≠ ⊥) : Nat.card H = 3 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp
      ((Subgroup.card_subgroup_dvd_card H).trans (card_dvd_three_of_odd hG hY)) with h | h
  · exact absurd (Subgroup.card_eq_one.mp h) hH
  · exact h

end Erdos1162

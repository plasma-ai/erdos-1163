module

public import Erdos1163.LargeAlternatingSection
public import Mathlib.GroupTheory.GroupAction.Primitive
import Erdos1163.LargeAlternatingPrimeImage
import Erdos1163.ManningTransitiveSupport

/-!
# Large alternating images in primitive groups omitting Alt

There is a threshold `N` such that no subgroup of a primitive group `G ≤ Perm X` with `Alt(X) ≰ G`
admits a homomorphism to `Perm Y` whose range contains `Alt(Y)` whenever some `p ≥ N` satisfies
`2*p ≤ |X|`, `8*|X| < p²` and `p ≤ |Y|`
(`exists_threshold_not_alternating_le_range_of_preprimitive`). The proof treats doubly transitive
groups separately and uses a short prime-order element to force double transitivity in the remaining
case.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

set_option exponentiation.threshold 1300 in
/-- A primitive permutation group that omits the ambient alternating group
cannot have a subgroup image containing the alternating group in a large
label degree. -/
theorem exists_threshold_not_alternating_le_range_of_preprimitive :
    ∃ N : ℕ, ∀ {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {G : Subgroup (Perm X)}, IsPreprimitive G X → ¬ alternatingGroup X ≤ G →
      ∀ (H : Subgroup G) (f : H →* Perm Y) {p : ℕ}, N ≤ p →
      2 * p ≤ Nat.card X → 8 * Nat.card X < p ^ 2 → p ≤ Nat.card Y →
      ¬ alternatingGroup Y ≤ f.range := by
  obtain ⟨N, hN⟩ := exists_threshold_short_prime_of_large_alternating_image
  refine ⟨max N (2 ^ 1300), ?_⟩
  intro X Y _ _ _ _ G hG hAlt H f p hNp htwop hdegree hY
  have hpX : p ≤ Nat.card X := by omega
  have hlargep : 2 ^ 1300 ≤ p := (le_max_right _ _).trans hNp
  have hp0 : 0 < p := (Nat.two_pow_pos _).trans_le hlargep
  have hsquare : Nat.card X < (Nat.card Y) ^ 2 :=
    ((by omega : Nat.card X ≤ 8 * Nat.card X).trans_lt hdegree).trans_le
      (Nat.pow_le_pow_left hY 2)
  by_cases h₂ : IsMultiplyPretransitive G X 2
  · exact not_alternating_le_range_of_two_pretransitive_of_sq (hlargep.trans hpX) h₂ hAlt
      hsquare H f
  · intro himage
    obtain ⟨ℓ, b, hℓ, htwo, _, hb, hbudget, a, ha, hsupp⟩ :=
      hN H f himage hp0 ((le_max_left _ _).trans hNp) htwop hdegree hY
    have ha' : orderOf a.val = ℓ := by simpa only [Subgroup.orderOf_coe] using ha
    exact h₂ (is_two_pretransitive_of_prime_order_small_motion hG hℓ htwo hb a.val ha' hsupp hbudget)

/-- info: 'Erdos1163.exists_threshold_not_alternating_le_range_of_preprimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_threshold_not_alternating_le_range_of_preprimitive

end Erdos1163

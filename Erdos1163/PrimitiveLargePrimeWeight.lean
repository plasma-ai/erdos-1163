module

public import Erdos1163.PrimitivePrimeCycle
public import Erdos1163.LargePrimeShellBudget
public import Erdos1163.LargePrimeSylow

/-!
# Large-prime shell weight in primitive groups

For primitive `G ≤ Perm X` omitting `Alt(X)`, `LargePrimeFixedPointBoundAt F R` requires each
order-`p` element, for prime `p` with `R²*|X| < p²` and `2*p ≤ |X|`, to fix at most `F*⌊|X|/p⌋`
points. It suffices to check elements of minimal support among those of order `p`, and
`RestrictedLargePrimeFixedPointBound` uses `F = R = 4`. Assuming `LargePrimeFixedPointBoundAt F R`
for `2 ≤ F ≤ R²`, the prime weight of `|G|` on `(x,2x]` is at most `2*(F+1)*|X|` whenever
`R²*|X| < x²` (`primitive_large_prime_shell_weight_le_mul_degree_at`).
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

universe u

/-- A bound on the fixed points of prime-order elements in primitive groups
omitting the alternating group. The coefficient is `F` and the cutoff is
`R ^ 2` times the degree. -/
def LargePrimeFixedPointBoundAt (F R : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] {G : Subgroup (Perm X)},
    IsPreprimitive G X → (¬ alternatingGroup X ≤ G) →
    ∀ {p : ℕ}, p.Prime → R ^ 2 * Nat.card X < p ^ 2 → 2 * p ≤ Nat.card X →
      ∀ g : G, orderOf g = p → (g : Perm X).supportᶜ.card ≤ F * (Nat.card X / p)

/-- The fixed-point estimate with coefficient four and cutoff sixteen. -/
abbrev RestrictedLargePrimeFixedPointBound : Prop := LargePrimeFixedPointBoundAt.{u} 4 4

/-- It suffices to bound the fixed points of an element moving the fewest
points among elements of the given prime order. -/
theorem largePrimeFixedPointBoundAt_of_min_support {F R : ℕ}
    (hmin : ∀ {X : Type u} [Fintype X] [DecidableEq X] {G : Subgroup (Perm X)},
      IsPreprimitive G X → (¬ alternatingGroup X ≤ G) →
      ∀ {p : ℕ}, p.Prime → R ^ 2 * Nat.card X < p ^ 2 → 2 * p ≤ Nat.card X →
        ∀ g : G, orderOf g = p →
          (∀ a : G, orderOf a = p → (g : Perm X).support.card ≤ (a : Perm X).support.card) →
          (g : Perm X).supportᶜ.card ≤ F * (Nat.card X / p)) :
    LargePrimeFixedPointBoundAt.{u} F R := by
  classical
  intro X _ _ G hG hAlt p hp hd hhalf g hg
  let P (k : ℕ) := ∃ a : G, orderOf a = p ∧ (a : Perm X).support.card = k
  have he : ∃ k, P k := ⟨_, g, hg, rfl⟩
  obtain ⟨a, ha, hcard⟩ := Nat.find_spec he
  have hleast (z : G) (hz : orderOf z = p) : (a : Perm X).support.card ≤ (z : Perm X).support.card := by
    rw [hcard]
    exact Nat.find_min' he (show P (z : Perm X).support.card from ⟨z, hz, rfl⟩)
  calc
    (g : Perm X).supportᶜ.card ≤ (a : Perm X).supportᶜ.card := by
      simp only [Finset.card_compl]
      exact Nat.sub_le_sub_left (hleast g hg) _
    _ ≤ _ := hmin hG hAlt hp hd hhalf a ha hleast

/-- The minimum-support reduction at the original cutoff. -/
theorem restrictedLargePrimeFixedPointBound_of_min_support
    (hmin : ∀ {X : Type u} [Fintype X] [DecidableEq X] {G : Subgroup (Perm X)},
      IsPreprimitive G X → (¬ alternatingGroup X ≤ G) →
      ∀ {p : ℕ}, p.Prime → 16 * Nat.card X < p ^ 2 → 2 * p ≤ Nat.card X →
        ∀ g : G, orderOf g = p →
          (∀ a : G, orderOf a = p → (g : Perm X).support.card ≤ (a : Perm X).support.card) →
          (g : Perm X).supportᶜ.card ≤ 4 * (Nat.card X / p)) :
    RestrictedLargePrimeFixedPointBound.{u} :=
  largePrimeFixedPointBoundAt_of_min_support (F := 4) (R := 4) hmin

private theorem prime_order_fixed_le_mul_div {X : Type u} [Fintype X] [DecidableEq X]
    {F R : ℕ} (hF : 2 ≤ F) (hfixed : LargePrimeFixedPointBoundAt.{u} F R) {G : Subgroup (Perm X)}
    (hG : IsPreprimitive G X) (hAlt : ¬ alternatingGroup X ≤ G)
    {p : ℕ} (hp : p.Prime) (hd : R ^ 2 * Nat.card X < p ^ 2) (g : G) (hg : orderOf g = p) :
    (g : Perm X).supportᶜ.card ≤ F * (Nat.card X / p) := by
  by_cases hhalf : 2 * p ≤ Nat.card X
  · exact hfixed hG hAlt hp hd hhalf g hg
  have hsmall := Nat.lt_of_not_ge hhalf
  have hdvd : p ∣ Nat.card G := hg ▸ orderOf_dvd_natCard g
  obtain ⟨hdp, hdp₂⟩ := primitive_prime_divisor_near_degree_of_half_lt hG hAlt hp hdvd hsmall
  have horder : orderOf (g : Perm X) = p := (Subgroup.orderOf_coe g).trans hg
  have hcard : (g : Perm X).support.card ≤ Nat.card X := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hcycle := Perm.isCycle_of_prime_order (horder.symm ▸ hp)
    (show (g : Perm X).support.card < 2 * orderOf (g : Perm X) by
      rw [horder]
      exact hcard.trans_lt hsmall)
  have hsupp : (g : Perm X).support.card = p := hcycle.orderOf.symm.trans horder
  have hdiv := Nat.div_pos hdp hp.pos
  rw [Finset.card_compl, ← Nat.card_eq_fintype_card, hsupp]
  exact (show Nat.card X - p ≤ 2 by omega).trans
    (hF.trans (Nat.le_mul_of_pos_right _ hdiv))

private theorem mul_div_lt_of_mul_lt_sq {F R d p : ℕ} (hFR : F ≤ R ^ 2)
    (hd : R ^ 2 * d < p ^ 2) : F * (d / p) < p := by
  by_contra! h
  apply (not_le_of_gt hd)
  calc
    p ^ 2 = p * p := pow_two _
    _ ≤ p * (F * (d / p)) := Nat.mul_le_mul_left _ h
    _ = F * ((d / p) * p) := by ac_rfl
    _ ≤ F * d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ R ^ 2 * d := Nat.mul_le_mul_right _ hFR

/-- The restricted fixed-point estimate implies a linear prime-weight bound
on every shell above the square-root cutoff for a primitive group. -/
theorem primitive_large_prime_shell_weight_le_mul_degree_at {X : Type u} [Fintype X] [DecidableEq X]
    {F R : ℕ} (hF : 2 ≤ F) (hFR : F ≤ R ^ 2) (hfixed : LargePrimeFixedPointBoundAt.{u} F R) {G : Subgroup (Perm X)}
    (hG : IsPreprimitive G X) (hAlt : ¬ alternatingGroup X ≤ G)
    (s : Finset ℕ) {x : ℕ} (hx : R ^ 2 * Nat.card X < x ^ 2)
    (hprime : ∀ p ∈ s, p.Prime ∧ x < p ∧ p ≤ 2 * x) :
    (∑ p ∈ s, (p - 1) * (Nat.card G).factorization p) ≤ (2 * (F + 1)) * Nat.card X := by
  let d := Nat.card X
  have hR : 1 ≤ R ^ 2 := (show 1 ≤ F by omega).trans hFR
  have hd : d < x ^ 2 := ((Nat.one_mul d).symm.le.trans (Nat.mul_le_mul_right d hR)).trans_lt hx
  have hxpos : 0 < x := Nat.pos_of_ne_zero fun h => by simp [h] at hx
  have hlocal (p : ℕ) (hp : p.Prime) (hxp : x < p) (g : G) (hg : orderOf g = p) :
      (g : Perm X).supportᶜ.card ≤ F * (d / p) ∧ (g : Perm X).support.card = p * (d / p) := by
    have hpd : R ^ 2 * d < p ^ 2 := hx.trans_le (Nat.pow_le_pow_left hxp.le 2)
    have hfix := prime_order_fixed_le_mul_div hF hfixed hG hAlt hp hpd g hg
    have hpow : (g : Perm X) ^ p = 1 := by
      rw [← (Subgroup.orderOf_coe g).trans hg]
      exact pow_orderOf_eq_one _
    exact ⟨hfix, support_card_eq_prime_mul_div_of_fixed_lt hp _ hpow
      (hfix.trans_lt (mul_div_lt_of_mul_lt_sq hFR hpd))⟩
  refine sum_large_prime_shell_weight_le_mul_degree (F := F) s _ hd hprime ?_ ?_
  · intro p hp
    obtain ⟨hp', hxp, _⟩ := hprime p hp
    exact factorization_subgroup_order_le_one_of_prime_support hp'
      (hd.trans_le (Nat.pow_le_pow_left hxp.le 2)) (fun g hg => (hlocal p hp' hxp g hg).2)
  · intro p hp hv
    obtain ⟨hp', hxp, _⟩ := hprime p hp
    let _ : Fact p.Prime := ⟨hp'⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (Nat.dvd_of_factorization_pos hv)
    obtain ⟨hfix, hsupp⟩ := hlocal p hp' hxp g hg
    have hnonidentity : (g : Perm X) ≠ 1 := by
      intro heq
      apply hp'.ne_one
      rw [← hg, ← Subgroup.orderOf_coe, heq, orderOf_one]
    have hsub : d - (g : Perm X).supportᶜ.card = (g : Perm X).support.card := by
      rw [Finset.card_compl, show d = Fintype.card X from Nat.card_eq_fintype_card,
        Nat.sub_sub_self (Finset.card_le_univ _)]
    refine ⟨(g : Perm X).supportᶜ.card, ?_, ?_, ?_⟩
    · refine hfix.trans ((Nat.le_div_iff_mul_le hxpos).mpr ?_)
      calc
        F * (d / p) * x ≤ F * (d / p) * p := Nat.mul_le_mul_left _ hxp.le
        _ = F * ((d / p) * p) := Nat.mul_assoc _ _ _
        _ ≤ F * d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    · rw [hsub]
      exact (Perm.one_lt_card_support_of_ne_one hnonidentity).pos
    · rw [hsub, hsupp]
      exact dvd_mul_right _ _
/-- The large-prime shell weight at the original cutoff. -/
theorem primitive_large_prime_shell_weight_le_ten_mul_degree {X : Type u} [Fintype X] [DecidableEq X]
    (hfixed : RestrictedLargePrimeFixedPointBound.{u}) {G : Subgroup (Perm X)}
    (hG : IsPreprimitive G X) (hAlt : ¬ alternatingGroup X ≤ G)
    (s : Finset ℕ) {x : ℕ} (hx : 16 * Nat.card X < x ^ 2)
    (hprime : ∀ p ∈ s, p.Prime ∧ x < p ∧ p ≤ 2 * x) :
    (∑ p ∈ s, (p - 1) * (Nat.card G).factorization p) ≤ 10 * Nat.card X :=
  primitive_large_prime_shell_weight_le_mul_degree_at (F := 4) (R := 4) (by decide) (by decide)
    hfixed hG hAlt s hx hprime

end Erdos1163

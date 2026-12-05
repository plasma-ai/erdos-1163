module

public import Erdos1162.TransitiveNilpotentSplitting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Erdos1162.OddTransitiveDegree
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.GroupTheory.Coset.Card

/-! The order of a transitive nilpotent group of odd order.

Let `G` be a finite nilpotent group of odd order acting faithfully and transitively on a set `Y`
of `n` points. Then `|G|² ≤ 3ⁿ`, that is `log₂ |G| ≤ (log₂ 3 / 2) n`. For a `p`-group with
`p ≥ 3` faithfulness suffices: `|G|` divides `n!`, Legendre's formula bounds the exponent of `p`
in `n!` by `n / (p - 1)`, and `p² ≤ 3^(p - 1)`. Otherwise the primary splitting writes `G` as
`P × O` with nontrivial factors acting faithfully on `a` and `b` points, where `ab = n` and
`a, b ≥ 3`, and induction on `|G|` with `a + b ≤ ab` finishes. The induction runs over the
actions on coset spaces, which stay in the universe of `G`. -/

@[expose] public section

namespace Erdos1162

open MulAction

universe u

/-- For `p ≥ 3`, `p² ≤ 3^(p - 1)`. -/
private lemma sq_le_three_pow_sub_one {p : ℕ} (hp : 3 ≤ p) : p ^ 2 ≤ 3 ^ (p - 1) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show m + 1 - 1 = m - 1 + 1 by omega, pow_succ 3 (m - 1)]
    nlinarith

/-- **Order of a permutation `p`-group.** A finite `p`-group `G`, for a prime `p ≥ 3`, acting
faithfully on a finite set `Y` has `|G|² ≤ 3^|Y|`, with `Nat.card` as the cardinality. -/
theorem card_sq_le_three_pow_of_isPGroup {G Y : Type*} [Group G] [Finite G] [MulAction G Y]
    [Finite Y] [FaithfulSMul G Y] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hG : IsPGroup p G) :
    Nat.card G ^ 2 ≤ 3 ^ Nat.card Y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
  -- Faithfulness embeds `G` in the symmetric group on `Y`, so `p ^ k ∣ |Y|!`.
  have hinj : Function.Injective (toPermHom G Y) := by
    rw [coe_toPermHom]
    exact toPerm_injective
  have hdvd := Subgroup.card_dvd_of_injective (toPermHom G Y) hinj
  rw [Nat.card_perm, hk] at hdvd
  -- Legendre's formula bounds the exponent: `k ≤ |Y| / (p - 1)`.
  have hkY : k * (p - 1) ≤ Nat.card Y := by
    rw [← Nat.le_div_iff_mul_le (by omega)]
    exact ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hdvd).trans
      (Nat.factorization_factorial_le_div_pred hp _)
  calc Nat.card G ^ 2 = (p ^ 2) ^ k := by rw [hk, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (3 ^ (p - 1)) ^ k := Nat.pow_le_pow_left (sq_le_three_pow_sub_one hp3) k
    _ = 3 ^ (k * (p - 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 3 ^ Nat.card Y := Nat.pow_le_pow_right (by norm_num) hkY

/-- The order bound on coset spaces: a finite nilpotent group `G` of odd order `n` acting
faithfully on a coset space `G ⧸ H` has `|G|² ≤ 3^|G ⧸ H|`. -/
private theorem card_sq_le_three_pow_card_quotient (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G], Nat.card G = n → Odd n →
      ∀ (H : Subgroup G) [FaithfulSMul G (G ⧸ H)], Nat.card G ^ 2 ≤ 3 ^ Nat.card (G ⧸ H) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ _ hn hodd H _
  subst hn
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [Nat.card_of_subsingleton (1 : G), one_pow]
    exact Nat.one_le_pow _ _ (by norm_num)
  rcases isPGroup_or_exists_mulEquiv_prod G with ⟨p, hp, hpG, hpg⟩ | ⟨P, O, _, _, hPO, ⟨e⟩⟩
  · -- `G` is a `p`-group, and `p ≥ 3` as `p` divides the odd order of `G`.
    obtain ⟨k, hk⟩ : Odd p := hodd.of_dvd_nat hpG
    exact card_sq_le_three_pow_of_isPGroup hp (by have := hp.two_le; omega) hpg
  · -- `G ≅ P × O`: induction on the factors, acting on `a` and `b` points with `a, b ≥ 3`.
    obtain ⟨HP, HO, _, _, hcard⟩ := exists_faithfulSMul_quotient_of_mulEquiv_prod (Y := G ⧸ H) e hPO
    have hGPO : Nat.card G = Nat.card P * Nat.card O := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    rw [hGPO] at hodd
    obtain ⟨hPodd, hOodd⟩ := Nat.odd_mul.mp hodd
    have hP1 : 1 < Nat.card P := Finite.one_lt_card
    have hO1 : 1 < Nat.card O := Finite.one_lt_card
    have ha : 3 ≤ Nat.card (P ⧸ HP) := three_le_card_of_odd hPodd
    have hb : 3 ≤ Nat.card (O ⧸ HO) := three_le_card_of_odd hOodd
    have hPb := ih (Nat.card P) (by rw [hGPO]; nlinarith) P rfl hPodd HP
    have hOb := ih (Nat.card O) (by rw [hGPO]; nlinarith) O rfl hOodd HO
    calc Nat.card G ^ 2 = Nat.card P ^ 2 * Nat.card O ^ 2 := by rw [hGPO, mul_pow]
      _ ≤ 3 ^ Nat.card (P ⧸ HP) * 3 ^ Nat.card (O ⧸ HO) := Nat.mul_le_mul hPb hOb
      _ ≤ 3 ^ (Nat.card (P ⧸ HP) * Nat.card (O ⧸ HO)) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ = 3 ^ Nat.card (G ⧸ H) := by rw [hcard]

/-- **Order bound.** A finite nilpotent group `G` of odd order acting faithfully and transitively
on a nonempty set `Y` of `n` points has `|G|² ≤ 3ⁿ`, with `Nat.card` as the cardinality. -/
theorem card_sq_le_three_pow {G : Type u} {Y : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    (hG : Odd (Nat.card G)) : Nat.card G ^ 2 ≤ 3 ^ Nat.card Y := by
  obtain ⟨H, _, hH⟩ := exists_faithfulSMul_quotient_card_eq (G := G) (Y := Y)
  rw [← hH]
  exact card_sq_le_three_pow_card_quotient _ G rfl hG H

/-- **Order bound, logarithmic form.** A finite nilpotent group `G` of odd order acting faithfully
and transitively on a nonempty set `Y` of `n` points has `log₂ |G| ≤ (log₂ 3 / 2) n`, as real
numbers, with `Nat.card` as the cardinality. -/
theorem logb_card_le_logb_three_div_two_mul_card {G : Type u} {Y : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    (hG : Odd (Nat.card G)) :
    Real.logb 2 (Nat.card G) ≤ Real.logb 2 3 / 2 * Nat.card Y := by
  have h : (Nat.card G : ℝ) ^ 2 ≤ (3 : ℝ) ^ Nat.card Y := by
    exact_mod_cast card_sq_le_three_pow (Y := Y) hG
  have hG0 : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hG0 2) h
  rw [Real.logb_pow, Real.logb_pow] at hlog
  push_cast at hlog
  linarith

end Erdos1162

module

public import Erdos1162.TransitiveNilpotentSplitting
public import Mathlib.Basic.Real.Basic
import Erdos1162.OddTransitiveDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normal generation in transitive nilpotent groups of odd order.

Let `G` be a finite nilpotent group of odd order acting faithfully and transitively on a set `Y`
of `n` points, and let `N` be a normal subgroup of `G`. Assume the prime-power hypothesis, that
`d_P(N) ≤ |Z| / p` for every `p`-group `P` with `p ≥ 3` acting faithfully and transitively on `Z`,
and the ternary hypothesis, that `d_P(N) ≤ 2|Z| / 9` for every `3`-group `P` acting faithfully and
transitively on `Z` with `|Z| ≠ 3`. Then `d_G(N) ≤ n / 3`, and `d_G(N) ≤ 2n / 9` unless `n = 3`
and `N ≠ 1`. All bounds are inequalities between real numbers.

If `|G|` is a power of a prime `p`, then `p ≥ 3` and the hypotheses apply. Otherwise the primary
splitting writes `G` as `P × O` with nontrivial factors of coprime odd orders acting faithfully on
`a` and `b` points, where `ab = n` and `a, b ≥ 3`. The coprime product bound and the bound `n / 3`
for the factors, by induction on `|G|`, give `d_G(N) ≤ max(a, b) / 3 ≤ n / 9`. The induction runs
over the actions on coset spaces, which stay in the universe of `G`. -/

@[expose] public section

namespace Erdos1162

open MulAction

universe u v

/-- **The prime-power hypothesis.** For every prime `p ≥ 3`, every finite `p`-group `P` (in
universe `u`) acting faithfully and transitively on a finite nonempty set `Z` (in universe `v`),
and every normal subgroup `N` of `P`, the normal generation number satisfies `d_P(N) ≤ |Z| / p`,
as real numbers, with `Nat.card` as the cardinality. -/
def PrimePowerHypothesis : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ (P : Type u) [Group P] [Finite P], IsPGroup p P →
    ∀ (Z : Type v) [MulAction P Z] [Finite Z] [Nonempty Z] [FaithfulSMul P Z]
      [IsPretransitive P Z] (N : Subgroup P) [N.Normal],
      (normalGenerationNumber N : ℝ) ≤ Nat.card Z / p

/-- **The ternary hypothesis.** For every finite `3`-group `P` (in universe `u`) acting faithfully
and transitively on a finite nonempty set `Z` (in universe `v`) with `|Z| ≠ 3`, and every normal
subgroup `N` of `P`, the normal generation number satisfies `d_P(N) ≤ 2|Z| / 9`, as real numbers,
with `Nat.card` as the cardinality. -/
def TernaryHypothesis : Prop :=
  ∀ (P : Type u) [Group P] [Finite P], IsPGroup 3 P →
    ∀ (Z : Type v) [MulAction P Z] [Finite Z] [Nonempty Z] [FaithfulSMul P Z]
      [IsPretransitive P Z], Nat.card Z ≠ 3 → ∀ (N : Subgroup P) [N.Normal],
      (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card Z / 9

/-- The split case: let `e : G ≃* P × O` with `P` and `O` nontrivial subgroups of coprime odd
orders, and let `G` act faithfully and transitively on a nonempty set `Y`. Suppose that every
normal subgroup of `P` has normal generation number at most `|P ⧸ K| / 3` for every coset space
`P ⧸ K` on which `P` acts faithfully, and likewise for `O`. Then every normal subgroup `N` of `G`
has `d_G(N) ≤ |Y| / 9`, as real numbers. -/
private theorem normalGenerationNumber_le_card_div_nine_of_mulEquiv_prod {G Y : Type*}
    [Group G] [Finite G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    {P O : Subgroup G} [Nontrivial P] [Nontrivial O] (hPO : (Nat.card P).Coprime (Nat.card O))
    (e : G ≃* P × O) (hPodd : Odd (Nat.card P)) (hOodd : Odd (Nat.card O))
    (hP : ∀ (K : Subgroup P) [FaithfulSMul P (P ⧸ K)] (M : Subgroup P) [M.Normal],
      (normalGenerationNumber M : ℝ) ≤ Nat.card (P ⧸ K) / 3)
    (hO : ∀ (K : Subgroup O) [FaithfulSMul O (O ⧸ K)] (M : Subgroup O) [M.Normal],
      (normalGenerationNumber M : ℝ) ≤ Nat.card (O ⧸ K) / 3)
    (N : Subgroup G) [N.Normal] : (normalGenerationNumber N : ℝ) ≤ Nat.card Y / 9 := by
  obtain ⟨HP, HO, _, _, hcard⟩ := exists_faithfulSMul_quotient_of_mulEquiv_prod (Y := Y) e hPO
  have ha : (3 : ℝ) ≤ Nat.card (P ⧸ HP) := by exact_mod_cast three_le_card_of_odd hPodd
  have hb : (3 : ℝ) ≤ Nat.card (O ⧸ HO) := by exact_mod_cast three_le_card_of_odd hOodd
  -- Transport `N` to the normal subgroup `e(N)` of `P × O` and bound by its projections.
  have : (N.map (e : G →* P × O)).Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hd : normalGenerationNumber N ≤
      max (normalGenerationNumber ((N.map (e : G →* P × O)).map (MonoidHom.fst P O)))
        (normalGenerationNumber ((N.map (e : G →* P × O)).map (MonoidHom.snd P O))) := by
    rw [← normalGenerationNumber_map_equiv e N]
    exact normalGenerationNumber_le_max_of_coprime hPO _
  have hdP := hP HP ((N.map (e : G →* P × O)).map (MonoidHom.fst P O))
  have hdO := hO HO ((N.map (e : G →* P × O)).map (MonoidHom.snd P O))
  -- With `a, b ≥ 3`, both `a / 3` and `b / 3` are at most `ab / 9`.
  rw [← hcard, Nat.cast_mul]
  calc (normalGenerationNumber N : ℝ)
      ≤ max (normalGenerationNumber ((N.map (e : G →* P × O)).map (MonoidHom.fst P O)) : ℝ)
          (normalGenerationNumber ((N.map (e : G →* P × O)).map (MonoidHom.snd P O))) := by
        exact_mod_cast hd
    _ ≤ Nat.card (P ⧸ HP) * Nat.card (O ⧸ HO) / 9 := by
        refine max_le (hdP.trans ?_) (hdO.trans ?_) <;>
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)] <;> nlinarith

/-- The bound `n / 3` on coset spaces: let `G` be a finite nilpotent group of odd order `n`
acting faithfully on a coset space `G ⧸ H`, and assume the prime-power hypothesis. Then every
normal subgroup `N` of `G` has `d_G(N) ≤ |G ⧸ H| / 3`, as real numbers. -/
private theorem normalGenerationNumber_le_card_quotient_div_three
    (hD1 : PrimePowerHypothesis.{u, u}) (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G], Nat.card G = n → Odd n →
      ∀ (H : Subgroup G) [FaithfulSMul G (G ⧸ H)] (N : Subgroup G) [N.Normal],
        (normalGenerationNumber N : ℝ) ≤ Nat.card (G ⧸ H) / 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ _ hn hodd H _ N _
  subst hn
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [(Subgroup.eq_bot_iff_forall N).mpr fun x _ => Subsingleton.elim x 1,
      normalGenerationNumber_bot, Nat.cast_zero]
    positivity
  rcases isPGroup_or_exists_mulEquiv_prod G with ⟨p, hp, hpG, hpg⟩ | ⟨P, O, _, _, hPO, ⟨e⟩⟩
  · -- `G` is a `p`-group, and `p ≥ 3` as `p` divides the odd order of `G`.
    obtain ⟨k, hk⟩ : Odd p := hodd.of_dvd_nat hpG
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc (normalGenerationNumber N : ℝ) ≤ Nat.card (G ⧸ H) / p := hD1 p hp hp3 G hpg (G ⧸ H) N
      _ ≤ Nat.card (G ⧸ H) / 3 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by exact_mod_cast hp3)
  · -- `G ≅ P × O`: the split case, with the bound for the factors by induction.
    have hGPO : Nat.card G = Nat.card P * Nat.card O := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    rw [hGPO] at hodd
    obtain ⟨hPodd, hOodd⟩ := Nat.odd_mul.mp hodd
    have hP1 : 1 < Nat.card P := Finite.one_lt_card
    have hO1 : 1 < Nat.card O := Finite.one_lt_card
    have hY : (0 : ℝ) ≤ Nat.card (G ⧸ H) := Nat.cast_nonneg _
    refine (normalGenerationNumber_le_card_div_nine_of_mulEquiv_prod (Y := G ⧸ H) hPO e hPodd
      hOodd (fun K _ M _ => ih (Nat.card P) (by rw [hGPO]; nlinarith) P rfl hPodd K M)
      (fun K _ M _ => ih (Nat.card O) (by rw [hGPO]; nlinarith) O rfl hOodd K M) N).trans ?_
    linarith

/-- **Normal generation, first bound.** Assume the prime-power hypothesis. Let `G` be a finite
nilpotent group of odd order acting faithfully and transitively on a nonempty set `Y` of `n`
points, and `N` a normal subgroup of `G`. Then `d_G(N) ≤ n / 3`, as real numbers, with `Nat.card`
as the cardinality. -/
theorem normalGenerationNumber_le_card_div_three (hD1 : PrimePowerHypothesis.{u, u})
    {G : Type u} {Y : Type*} [Group G] [Finite G] [Group.IsNilpotent G] [MulAction G Y]
    [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y] (hG : Odd (Nat.card G))
    (N : Subgroup G) [N.Normal] : (normalGenerationNumber N : ℝ) ≤ Nat.card Y / 3 := by
  obtain ⟨H, _, hH⟩ := exists_faithfulSMul_quotient_card_eq (G := G) (Y := Y)
  rw [← hH]
  exact normalGenerationNumber_le_card_quotient_div_three hD1 _ G rfl hG H N

/-- **Normal generation, second bound.** Assume the prime-power hypothesis and the ternary
hypothesis. Let `G` be a finite nilpotent group of odd order acting faithfully and transitively
on a nonempty set `Y` of `n` points, and `N` a normal subgroup of `G`. Unless `n = 3` and
`N ≠ 1`, `d_G(N) ≤ 2n / 9`, as real numbers, with `Nat.card` as the cardinality. -/
theorem normalGenerationNumber_le_two_mul_card_div_nine (hD1 : PrimePowerHypothesis.{u, u})
    (hD2 : TernaryHypothesis.{u, u}) {G : Type u} {Y : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    (hG : Odd (Nat.card G)) (N : Subgroup G) [N.Normal] (hN : Nat.card Y ≠ 3 ∨ N = ⊥) :
    (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card Y / 9 := by
  obtain ⟨H, _, hH⟩ := exists_faithfulSMul_quotient_card_eq (G := G) (Y := Y)
  rw [← hH] at hN ⊢
  have hY : (0 : ℝ) ≤ Nat.card (G ⧸ H) := Nat.cast_nonneg _
  rcases hN with hn | rfl
  swap
  · rw [normalGenerationNumber_bot, Nat.cast_zero]
    positivity
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [(Subgroup.eq_bot_iff_forall N).mpr fun x _ => Subsingleton.elim x 1,
      normalGenerationNumber_bot, Nat.cast_zero]
    positivity
  rcases isPGroup_or_exists_mulEquiv_prod G with ⟨p, hp, hpG, hpg⟩ | ⟨P, O, _, _, hPO, ⟨e⟩⟩
  · -- `G` is a `p`-group with `p` odd: the ternary hypothesis for `p = 3`, and `n / p` otherwise.
    obtain ⟨k, hk⟩ : Odd p := hG.of_dvd_nat hpG
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    rcases hp3.eq_or_lt with rfl | hp5
    · exact hD2 G hpg (G ⧸ H) hn N
    · have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
      calc (normalGenerationNumber N : ℝ) ≤ Nat.card (G ⧸ H) / p :=
            hD1 p hp hp3 G hpg (G ⧸ H) N
        _ ≤ Nat.card (G ⧸ H) / 5 := div_le_div_of_nonneg_left hY (by norm_num) hp5'
        _ ≤ 2 * Nat.card (G ⧸ H) / 9 := by linarith
  · -- `G ≅ P × O`: the split case, with the first bound for the factors.
    have hGPO : Nat.card G = Nat.card P * Nat.card O := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    obtain ⟨hPodd, hOodd⟩ := Nat.odd_mul.mp (hGPO ▸ hG)
    refine (normalGenerationNumber_le_card_div_nine_of_mulEquiv_prod (Y := G ⧸ H) hPO e hPodd
      hOodd (fun K _ M _ => normalGenerationNumber_le_card_div_three hD1 hPodd M (Y := P ⧸ K))
      (fun K _ M _ => normalGenerationNumber_le_card_div_three hD1 hOodd M (Y := O ⧸ K))
      N).trans ?_
    linarith

open scoped Classical in
/-- **Normal generation.** Assume the prime-power hypothesis and the ternary hypothesis. Let `G`
be a finite nilpotent group of odd order acting faithfully and transitively on a nonempty set `Y`
of `n` points, and `N` a normal subgroup of `G`. Then `d_G(N) ≤ 2n / 9 + ε`, as real numbers,
where `ε = n / 9` if `n = 3` and `N ≠ 1`, and `ε = 0` otherwise. -/
theorem normalGenerationNumber_le_two_mul_card_div_nine_add (hD1 : PrimePowerHypothesis.{u, u})
    (hD2 : TernaryHypothesis.{u, u}) {G : Type u} {Y : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y] [IsPretransitive G Y]
    (hG : Odd (Nat.card G)) (N : Subgroup G) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤
      2 * Nat.card Y / 9 + if Nat.card Y = 3 ∧ N ≠ ⊥ then (Nat.card Y : ℝ) / 9 else 0 := by
  split_ifs with h
  · have := normalGenerationNumber_le_card_div_three hD1 hG N (Y := Y)
    linarith
  · rw [add_zero]
    exact normalGenerationNumber_le_two_mul_card_div_nine hD1 hD2 hG N
      ((not_and_or.mp h).imp id not_not.mp)

end Erdos1162

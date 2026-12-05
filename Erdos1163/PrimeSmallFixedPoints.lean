module

public import Erdos1163.PrimeNormalizerMotion
import Erdos1163.LargePrimeSylow
import Erdos1163.PrimeSmallEnlargement
import Erdos1163.SylowOrbitNormalizer

/-!
# Fixed points of prime-order elements in doubly transitive groups

Let `G ≤ Perm X` be doubly transitive with `Alt(X) ≰ G`, and let `g ∈ G` have minimal support size
among elements of prime order `p`. If `|X| < p²` and `g` fixes fewer than `p` points, its number of
fixed points is at most `20` times its number of nontrivial cycles
(`fixed_points_le_twenty_mul_cycle_count_of_lt_prime`). The proof combines the Sylow and normalizer
estimates with a small supported enlargement.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction Subgroup
open scoped Pointwise

namespace Erdos1163

/-- In a doubly transitive group, a minimum-support prime-order element
fixing fewer than `p` points fixes at most twenty times its cycle count. -/
theorem fixed_points_le_twenty_mul_cycle_count_of_lt_prime {X : Type*}
    [Fintype X] [DecidableEq X] {G : Subgroup (Perm X)}
    (htwo : IsMultiplyPretransitive G X 2) (hAlt : ¬ alternatingGroup X ≤ G)
    (g : G) {p : ℕ} (hp : p.Prime) (hg : orderOf g = p)
    (hdeg : Nat.card X < p ^ 2) (hf : g.val.supportᶜ.card < p)
    (hmin : ∀ z : G, orderOf z = p → g.val.support.card ≤ z.val.support.card) :
    g.val.supportᶜ.card ≤ 20 * g.val.cycleType.card := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let q := g.val.cycleType.card
  let f := g.val.supportᶜ.card
  by_contra! hbad
  have hbad' : 20 * q < f := hbad
  have ho : orderOf (g : Perm X) = p := (Subgroup.orderOf_coe g).trans hg
  have hsupp : g.val.support.card = p * q :=
    support_card_eq_prime_mul_cycle_count _ (ho ▸ pow_orderOf_eq_one _)
  have hg₀ : g.val ≠ 1 := by
    intro he
    exact hp.ne_one (ho.symm.trans (he ▸ orderOf_one))
  have hq : 0 < q := by
    have h := Perm.one_lt_card_support_of_ne_one hg₀
    by_contra! hzero
    have hz : q = 0 := by omega
    rw [hsupp, hz, Nat.mul_zero] at h
    omega
  have hq' : q < p := by
    by_contra! h
    have hcard : g.val.support.card ≤ Nat.card X := by
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    exact hdeg.not_ge (calc
      p ^ 2 = p * p := pow_two _
      _ ≤ p * q := Nat.mul_le_mul_left _ h
      _ ≤ Nat.card X := hsupp ▸ hcard)
  have hcard : Nat.card X = p * q + f := by
    rw [Nat.card_eq_fintype_card, ← hsupp, show f = g.val.supportᶜ.card from rfl,
      Finset.card_add_card_compl]
  have hsmall : Nat.card X < p * (q + 1) := by
    rw [hcard, Nat.mul_succ]
    exact Nat.add_lt_add_left hf _
  have hpowers : Nat.card (zpowers g) = p := (Nat.card_zpowers g).trans hg
  have hpg : IsPGroup p (zpowers g) := IsPGroup.of_card (hpowers.trans (pow_one p).symm)
  obtain ⟨P, hle⟩ := hpg.exists_le_sylow
  have hPcard : Nat.card P = p := sylow_card_eq_prime_of_min_prime_support P hq' hsmall
    (hg ▸ orderOf_dvd_natCard g) (fun z hz => hsupp ▸ hmin z hz)
  have hP : (P : Subgroup G) = zpowers g :=
    (eq_of_le_of_card_ge hle (hPcard.trans hpowers.symm).le).symm
  let F := normalizerFixedPoints (X := X) (P : Subgroup G)
  let N := normalizer (P : Set G)
  have hF : (F : Set X) = (↑(g.val.supportᶜ) : Set X) := by
    change (normalizerFixedPoints (X := X) (P : Subgroup G) : Set X) = _
    rw [hP, normalizerFixedPoints_zpowers_eq]
  have hcF : Nat.card F = f := by
    change Nat.card (F : Set X) = _
    rw [hF, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcY : Nat.card (Fᶜ : SubMulAction N X) = p * q := by
    change Nat.card ((F : Set X)ᶜ : Set X) = _
    rw [hF, ← Finset.coe_compl, compl_compl, Nat.card_coe_set_eq, Set.ncard_coe_finset, hsupp]
  let _ : Nontrivial F := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcF]; omega)
  let _ : IsMultiplyPretransitive N F 2 := sylow_normalizer_isMultiplyPretransitive_fixedPoints P htwo
  have htrans : IsPretransitive N F := isPretransitive_of_is_two_pretransitive
  obtain ⟨H, s, hH, hsupport, hcount, a, y, ha, hy, t, ht⟩ :=
    exists_prime_small_enlargement (isPreprimitive_of_is_two_pretransitive htwo) hp g hg (by omega) hf
  have haF : a ∈ (F : Set X) := by
    rw [hF]
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp ha).2
  have hyF : y ∉ (F : Set X) := by
    rw [hF]
    exact fun h => (Finset.mem_compl.mp h) hy
  let aF : F := ⟨a, haF⟩
  obtain ⟨r, hr, hmove⟩ := exists_normalizer_stabilizes_orbit_moves_fixedPoint P hPcard htrans
    (by rw [hcY, hcF]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos) aF y hyF
  have hry : r • y ∈ orbit (P : Subgroup G) y := by
    rw [← hr]
    exact Set.smul_mem_smul_set (mem_orbit_self y)
  have hit : r • a ≠ a := fun h => hmove (Subtype.ext h)
  obtain ⟨n, hn, hmotion⟩ := exists_normalizer_motion_of_orbit_translator P
    (hP ▸ hH) s hsupport haF t ht r hit hry
  have hfilter : s.filter (· ∈ fixedPoints (P : Subgroup G) X) = s \ g.val.support := by
    ext x
    change x ∈ s.filter (· ∈ (F : Set X)) ↔ _
    rw [Finset.mem_filter, Finset.mem_sdiff, hF]
    simp only [Finset.mem_coe, Finset.mem_compl]
  have hmotion' : ∃ n : N, toPermHom N F n ≠ 1 ∧
      (toPermHom N F n).support.card ≤ 2 * q :=
    ⟨n, hn, hmotion.trans (by rw [hfilter]; exact Nat.mul_le_mul_left _ hcount)⟩
  change ∃ n : normalizer ((P : Subgroup G) : Set G),
    toPermHom _ (normalizerFixedPoints (X := X) (P : Subgroup G)) n ≠ 1 ∧
    (toPermHom _ (normalizerFixedPoints (X := X) (P : Subgroup G)) n).support.card ≤ 2 * q at hmotion'
  rw [hP] at hmotion'
  have hbound := fixedPoints_card_le_twenty_mul_of_normalizer_motion htwo hAlt g hg hq P hP
    ((card_normalizer_nonfixed_eq_support g).trans hsupp)
    ((card_normalizer_fixed_eq_compl_support g).trans_lt hf) hmotion'
  rw [card_normalizer_fixed_eq_compl_support] at hbound
  exact hbad'.not_ge hbound

/--
info: 'Erdos1163.fixed_points_le_twenty_mul_cycle_count_of_lt_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fixed_points_le_twenty_mul_cycle_count_of_lt_prime

end Erdos1163

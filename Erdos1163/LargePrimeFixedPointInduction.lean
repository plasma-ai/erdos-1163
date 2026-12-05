module

public import Erdos1163.PrimitiveLargePrimeWeight
import Erdos1163.LargeAlternatingPrimitiveImage
import Erdos1163.PrimeSmallFixedPoints
import Erdos1163.PrimeTerminalSupport
import Erdos1163.PrimeOrbitInductionStep
import Erdos1163.PrimeTerminalOrbitBudget

/-!
# Large-prime fixed-point bound by induction on degree

Some cutoff `R` with `21 ≤ R²` satisfies `LargePrimeFixedPointBoundAt 21 R`
(`exists_largePrimeFixedPointBoundAt`). In every primitive group `G ≤ Perm X` with `Alt(X) ≰ G`, an
element of prime order `p` fixes at most `21 * ⌊|X|/p⌋` points whenever `R² * |X| < p²` and
`2*p ≤ |X|`. The proof inducts on the degree and combines bounds on terminal orbits with the doubly
transitive case.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction Subgroup

namespace Erdos1163

universe u

private theorem prime_fixedPoint_budget_of_half_lt {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (hG : IsPreprimitive G X) (hAlt : ¬ alternatingGroup X ≤ G)
    {p : ℕ} (hp : p.Prime) (hhalf : Nat.card X < 2 * p) (g : G) (hg : orderOf g = p) :
    p * (g.val.supportᶜ.card + 1) ≤ 21 * g.val.support.card := by
  have hdvd : p ∣ Nat.card G := hg ▸ orderOf_dvd_natCard g
  obtain ⟨_, hdp⟩ := primitive_prime_divisor_near_degree_of_half_lt hG hAlt hp hdvd hhalf
  have horder : orderOf g.val = p := (Subgroup.orderOf_coe g).trans hg
  have hle : g.val.support.card ≤ Nat.card X := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hcycle := Perm.isCycle_of_prime_order (horder.symm ▸ hp)
    (show g.val.support.card < 2 * orderOf g.val by rw [horder]; exact hle.trans_lt hhalf)
  have hsupp : g.val.support.card = p := hcycle.orderOf.symm.trans horder
  rw [Finset.card_compl, ← Nat.card_eq_fintype_card, hsupp]
  exact (Nat.mul_le_mul_left p (show Nat.card X - p + 1 ≤ 21 by omega)).trans_eq (Nat.mul_comm p 21)

private theorem prime_fixedPoint_budget_of_min_support {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} {p : ℕ} (g : G) (hg : orderOf g = p)
    (hbound : ∀ g : G, orderOf g = p →
      (∀ a : G, orderOf a = p → g.val.support.card ≤ a.val.support.card) →
      p * (g.val.supportᶜ.card + 1) ≤ 21 * g.val.support.card) :
    p * (g.val.supportᶜ.card + 1) ≤ 21 * g.val.support.card := by
  classical
  let P (m : ℕ) := ∃ a : G, orderOf a = p ∧ a.val.support.card = m
  have he : ∃ m, P m := ⟨_, g, hg, rfl⟩
  obtain ⟨a, ha, hm⟩ := Nat.find_spec he
  have hmin (b : G) (hb : orderOf b = p) : a.val.support.card ≤ b.val.support.card := by
    rw [hm]
    exact Nat.find_min' he ⟨b, hb, rfl⟩
  have hfix : g.val.supportᶜ.card ≤ a.val.supportᶜ.card := by
    simp only [Finset.card_compl]
    exact Nat.sub_le_sub_left (hmin g hg) _
  exact (Nat.mul_le_mul_left p (Nat.succ_le_succ hfix)).trans
    ((hbound a ha hmin).trans (Nat.mul_le_mul_left 21 (hmin g hg)))

/-- A sufficiently large constant cutoff guarantees the fixed-point estimate
for all primitive permutation groups that omit the alternating group. -/
theorem exists_largePrimeFixedPointBoundAt : ∃ R : ℕ, 21 ≤ R ^ 2 ∧ LargePrimeFixedPointBoundAt.{u} 21 R := by
  classical
  obtain ⟨N, hN⟩ := exists_threshold_not_alternating_le_range_of_preprimitive.{u, u}
  let R := N + 21
  have hR : R ≤ R ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right R (by dsimp [R]; omega)
  have hR₁ : 21 ≤ R ^ 2 := (show 21 ≤ R by dsimp [R]; omega).trans hR
  have hRN : N ≤ R ^ 2 := (Nat.le_add_right N 21).trans hR
  have hbudget (p : ℕ) (hp : p.Prime) (d : ℕ) :
      ∀ {X : Type u} [Fintype X] [DecidableEq X] {G : Subgroup (Perm X)}, Nat.card X = d →
        IsPreprimitive G X → ¬ alternatingGroup X ≤ G → R ^ 2 * d < p ^ 2 →
        ∀ g : G, orderOf g = p → p * (g.val.supportᶜ.card + 1) ≤ 21 * g.val.support.card := by
    let _ : Fact p.Prime := ⟨hp⟩
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro X _ _ G hX hG hAlt hdegree g hg
      subst d
      by_cases hhalf : 2 * p ≤ Nat.card X
      · apply prime_fixedPoint_budget_of_min_support g hg
        intro g hg hmin
        let q := g.val.cycleType.card
        have ho : orderOf g.val = p := (Subgroup.orderOf_coe g).trans hg
        have hsupp : g.val.support.card = p * q :=
          support_card_eq_prime_mul_cycle_count _ (ho ▸ pow_orderOf_eq_one _)
        have hsupp_le : g.val.support.card ≤ Nat.card X := by
          rw [Nat.card_eq_fintype_card]
          exact Finset.card_le_univ _
        have hsquare : Nat.card X < p ^ 2 :=
          ((Nat.one_mul (Nat.card X)).symm.le.trans
            (Nat.mul_le_mul_right _ (by omega : 1 ≤ R ^ 2))).trans_lt hdegree
        have hq : 0 < q := by
          have hne : g.val ≠ 1 := orderOf_eq_one_iff.not.mp (by rw [ho]; exact hp.ne_one)
          have hs := Perm.one_lt_card_support_of_ne_one hne
          exact Nat.pos_of_ne_zero fun he => by rw [hsupp, he, Nat.mul_zero] at hs; omega
        have hqp : q < p := by
          by_contra! hc
          rw [hsupp] at hsupp_le
          exact hsquare.not_ge ((pow_two p ▸ Nat.mul_le_mul_left p hc).trans hsupp_le)
        have hpR : R ^ 2 < p := by
          apply Nat.lt_of_mul_lt_mul_right
          calc
            R ^ 2 * p ≤ R ^ 2 * Nat.card X := Nat.mul_le_mul_left _ (by omega)
            _ < p * p := (pow_two p) ▸ hdegree
        have hp₂ : 2 < p := (show 2 ≤ R ^ 2 by omega).trans_lt hpR
        have hNp : N ≤ p := hRN.trans hpR.le
        have h8 : 8 * Nat.card X < p ^ 2 :=
          (Nat.mul_le_mul_right _ (by omega : 8 ≤ R ^ 2)).trans_lt hdegree
        by_cases hproper : g.val.support = Finset.univ
        · have hf : g.val.supportᶜ.card = 0 := by rw [hproper, Finset.compl_univ, Finset.card_empty]
          rw [hf, Nat.zero_add, Nat.mul_one, hsupp, Nat.mul_left_comm 21 p]
          exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) hq)
        obtain ⟨A, S, a, hA, horder, hmem, hS, ha, hcover, hmeet⟩ :=
          exists_terminal_support_of_prime_order hG hp hp₂ hq hqp g hg hsupp hproper
        let H := supportGenerated A S
        let gH : H := ⟨g.val, Subgroup.subset_closure ⟨hmem, hS⟩⟩
        have hgH : orderOf gH = p := (Subgroup.orderOf_coe gH).symm.trans ho
        have hSnonempty : S.Nonempty := (Finset.card_pos.mp (hsupp.symm ▸ Nat.mul_pos hp.pos hq)).mono hS
        have hsize : 2 ≤ S.card :=
          (show 2 ≤ g.val.support.card by rw [hsupp]; exact hp.two_le.trans (Nat.le_mul_of_pos_right p hq)).trans
            (Finset.card_le_card hS)
        have hnot : a ∉ S := Finset.mem_compl.mp (ha.symm ▸ Finset.mem_singleton_self a)
        have hSproper : (S : Set X) ≠ Set.univ := fun he =>
          hnot (show a ∈ (S : Set X) by rw [he]; trivial)
        let _ : Fintype (orbitRel.Quotient H X) := Fintype.ofFinite _
        have hlocal : ∀ o : orbitRel.Quotient H X, 2 ≤ Nat.card o.orbit →
            p * (Nat.card {x : o.orbit // gH • x = x} + 1) ≤
              21 * Nat.card {x : o.orbit // gH • x ≠ x} := by
          intro o hO
          have horbit : orbit H o.out = o.orbit := by
            rw [← orbitRel.Quotient.orbit_mk, Quotient.out_eq']
          have hx : o.out ∈ S := by
            apply (hcover _).mpr
            intro hfixed
            let _ : Fintype (orbit H o.out) := Fintype.ofFinite _
            have hcard : Nat.card (orbit H o.out) = 1 := by
              rw [Nat.card_eq_fintype_card]
              exact mem_fixedPoints_iff_card_orbit_eq_one.mp hfixed
            rw [horbit] at hcard
            omega
          obtain ⟨y, hy, hyo⟩ := hmeet _ hx
          have hmove : ∃ y : o.orbit, gH • y ≠ y :=
            ⟨⟨y, horbit ▸ hyo⟩, fun he => Perm.mem_support.mp hy (congrArg Subtype.val he)⟩
          exact prime_orbit_induction_step hA hnot hp hsquare horder
            (fun J f hf => hN hG hAlt J f hNp hhalf h8 hf)
            (fun {Y} _ _ _ hY hK hAltK b hb =>
              ih (Nat.card Y) hY rfl hK hAltK
                ((Nat.mul_le_mul_left (R ^ 2) hY.le).trans_lt hdegree) b hb)
            gH hgH o hmove
        by_cases hT : ∃ x ∈ S, orbit H x = (S : Set X)
        · obtain ⟨x, _, hx⟩ := hT
          have htwo := is_two_pretransitive_of_transitive_support hG hA hx hsize hSproper
          have hle := terminal_mul_card_support_compl_le_of_orbitwise gH ha hcover hSnonempty hlocal
          have hf : g.val.supportᶜ.card < p := by
            apply Nat.lt_of_mul_lt_mul_left (a := p)
            calc
              p * g.val.supportᶜ.card ≤ 21 * g.val.support.card := hle
              _ ≤ R ^ 2 * Nat.card X := Nat.mul_le_mul hR₁ hsupp_le
              _ < p * p := pow_two p ▸ hdegree
          have hfix := fixed_points_le_twenty_mul_cycle_count_of_lt_prime htwo hAlt g hp hg hsquare hf hmin
          rw [hsupp, Nat.mul_left_comm 21 p]
          exact Nat.mul_le_mul_left p (show g.val.supportᶜ.card + 1 ≤ 21 * q by
            change g.val.supportᶜ.card ≤ 20 * q at hfix
            omega)
        · exact terminal_mul_card_support_compl_add_one_le_of_orbitwise gH ha hcover hSnonempty
            (fun x hx he => hT ⟨x, hx, he⟩) hlocal
      · exact prime_fixedPoint_budget_of_half_lt hG hAlt hp (Nat.lt_of_not_ge hhalf) g hg
  refine ⟨R, hR₁, ?_⟩
  intro X _ _ G hG hAlt p hp hdegree _ g hg
  let _ : Fact p.Prime := ⟨hp⟩
  have h := hbudget p hp (Nat.card X) rfl hG hAlt hdegree g hg
  have hle : g.val.support.card ≤ Nat.card X := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have ho : orderOf g.val = p := (Subgroup.orderOf_coe g).trans hg
  have hsupp : g.val.support.card = p * g.val.cycleType.card :=
    support_card_eq_prime_mul_cycle_count _ (ho ▸ pow_orderOf_eq_one _)
  have hq : g.val.cycleType.card ≤ Nat.card X / p :=
    (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [Nat.mul_comm, ← hsupp]; exact hle)
  have hle' : g.val.supportᶜ.card + 1 ≤ 21 * g.val.cycleType.card := by
    rw [hsupp, Nat.mul_left_comm 21 p] at h
    exact Nat.le_of_mul_le_mul_left h hp.pos
  exact (Nat.le_succ _).trans (hle'.trans (Nat.mul_le_mul_left _ hq))

/-- info: 'Erdos1163.exists_largePrimeFixedPointBoundAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_largePrimeFixedPointBoundAt

end Erdos1163

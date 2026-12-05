module

public import Erdos1163.PrimeOrbitFixedPointBudget
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Set.Card

/-!
# Slack accounting on terminal orbits

The set `terminalNontrivialOrbits` indexes the nonsingleton orbits. If a permutation group `H` fixes
exactly one point and has a nonsingleton orbit, let `F` and `M` count the fixed and moved points of
`g ∈ H`, with `Fₒ,Mₒ` the corresponding counts on orbit `o`. Assuming `p*(Fₒ+1) ≤ C*Mₒ` on every
nonsingleton orbit, `terminal_mul_card_support_compl_le_of_orbitwise` gives `p*F ≤ C*M`, and
`terminal_mul_card_support_compl_add_one_le_of_orbitwise` gives `p*(F+1) ≤ C*M` when at least two
such orbits exist.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

/-- The nontrivial orbit labels of the terminal action. -/
noncomputable def terminalNontrivialOrbits (G X : Type*) [Group G] [MulAction G X]
    [Fintype (orbitRel.Quotient G X)] : Finset (orbitRel.Quotient G X) :=
  Finset.univ.filter (fun o : orbitRel.Quotient G X => 2 ≤ Nat.card o.orbit)

private theorem mk_mem_terminalNontrivialOrbits_iff_not_fixed {G X : Type*}
    [Group G] [Finite X] [MulAction G X] [Fintype (orbitRel.Quotient G X)] (x : X) :
    (Quotient.mk'' x : orbitRel.Quotient G X) ∈ terminalNontrivialOrbits G X ↔
      x ∉ fixedPoints G X := by
  classical
  let _ : Fintype (orbit G x) := Fintype.ofFinite _
  have hfixed : x ∈ fixedPoints G X ↔ Nat.card (orbit G x) = 1 := by
    simpa only [← Nat.card_eq_fintype_card] using
      (mem_fixedPoints_iff_card_orbit_eq_one (M := G) (a := x))
  let _ : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
  have hpos : 0 < Nat.card (orbit G x) := Nat.card_pos
  simp only [terminalNontrivialOrbits, Finset.mem_filter, Finset.mem_univ, true_and,
    orbitRel.Quotient.orbit_mk, hfixed]
  omega

/-- A nonempty union of all nonsingleton orbits gives at least one
nontrivial orbit label. -/
theorem one_le_card_terminalNontrivialOrbits_of_nonempty {G X : Type*}
    [Group G] [Finite X] [MulAction G X] [Fintype (orbitRel.Quotient G X)] {S : Finset X}
    (hcover : ∀ x, x ∈ S ↔ x ∉ fixedPoints G X) (hS : S.Nonempty) :
    1 ≤ (terminalNontrivialOrbits G X).card := by
  obtain ⟨x, hx⟩ := hS
  exact (Finset.one_le_card).mpr ⟨Quotient.mk'' x,
    (mk_mem_terminalNontrivialOrbits_iff_not_fixed x).mpr ((hcover x).mp hx)⟩

/-- When the union of nonsingleton orbits is nonempty, it has at least
two orbit labels exactly when no orbit equals the whole union. -/
theorem two_le_card_terminalNontrivialOrbits_iff {G X : Type*}
    [Group G] [Finite X] [MulAction G X] [Fintype (orbitRel.Quotient G X)] {S : Finset X}
    (hcover : ∀ x, x ∈ S ↔ x ∉ fixedPoints G X) (hS : S.Nonempty) :
    2 ≤ (terminalNontrivialOrbits G X).card ↔ ∀ x ∈ S, orbit G x ≠ (S : Set X) := by
  classical
  constructor
  · intro horbits x _ heq
    have hlabel (o : orbitRel.Quotient G X) (ho : o ∈ terminalNontrivialOrbits G X) :
        o = Quotient.mk'' x := by
      let y := o.out
      have hy : (Quotient.mk'' y : orbitRel.Quotient G X) = o := Quotient.out_eq' o
      have hy' : (Quotient.mk'' y : orbitRel.Quotient G X) ∈ terminalNontrivialOrbits G X :=
        hy.symm ▸ ho
      have hyS : y ∈ S := (hcover y).mpr
        ((mk_mem_terminalNontrivialOrbits_iff_not_fixed y).mp hy')
      have hyO : y ∈ orbitRel.Quotient.orbit (Quotient.mk'' x : orbitRel.Quotient G X) := by
        rw [orbitRel.Quotient.orbit_mk, heq]
        exact hyS
      exact hy.symm.trans (orbitRel.Quotient.mem_orbit.mp hyO)
    obtain ⟨o, r, ho, hr, hne⟩ := Finset.one_lt_card_iff.mp horbits
    exact hne ((hlabel o ho).trans (hlabel r hr).symm)
  · intro hno
    obtain ⟨x, hx⟩ := hS
    have hsub : orbit G x ⊆ (S : Set X) := by
      intro y hy
      apply (hcover y).mpr
      intro hfixed
      have heq := (mem_fixedPoints'.mp hfixed) x (mem_orbit_symm.mp hy)
      exact (hcover x).mp hx (heq.symm ▸ hfixed)
    obtain ⟨y, hy, hyout⟩ := Set.exists_of_ssubset
      (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hno x hx⟩)
    apply Finset.one_lt_card_iff.mpr
    refine ⟨Quotient.mk'' y, Quotient.mk'' x, ?_, ?_, ?_⟩
    · exact (mk_mem_terminalNontrivialOrbits_iff_not_fixed y).mpr ((hcover y).mp hy)
    · exact (mk_mem_terminalNontrivialOrbits_iff_not_fixed x).mpr ((hcover x).mp hx)
    · intro he
      exact hyout (orbitRel.Quotient.mem_orbit.mpr he)

/-- The fixed and moved points of a permutation subgroup element are its
support complement and its support, respectively. -/
theorem card_smul_fixed_and_moved_eq_support {X : Type*} [Fintype X] [DecidableEq X]
    {H : Subgroup (Perm X)} (g : H) :
    Nat.card {x : X // g • x = x} = (g : Perm X).supportᶜ.card ∧
    Nat.card {x : X // g • x ≠ x} = (g : Perm X).support.card := by
  classical
  let ef : {x : X // g • x = x} ≃ ↑((g : Perm X).supportᶜ) :=
    Equiv.subtypeEquivRight fun x => by
      change (g : Perm X) x = x ↔ x ∈ (g : Perm X).supportᶜ
      simp only [Finset.mem_compl, Perm.mem_support, not_not]
  let em : {x : X // g • x ≠ x} ≃ ↑((g : Perm X).support) :=
    Equiv.subtypeEquivRight fun _ => Perm.mem_support.symm
  exact ⟨(Nat.card_congr ef).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)),
    (Nat.card_congr em).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))⟩

/-- The unique singleton orbit consumes one unit of slack. The other
units supplied by the nontrivial orbit bounds remain available globally. -/
theorem terminal_mul_card_support_compl_add_slack_le_of_orbitwise {X : Type*}
    [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)} [Fintype (orbitRel.Quotient H X)]
    (g : H) {S : Finset X} {a : X} (hcompl : Sᶜ = {a})
    (hcover : ∀ x, x ∈ S ↔ x ∉ fixedPoints H X) {p C k : ℕ}
    (hk : k + 1 ≤ (terminalNontrivialOrbits H X).card)
    (hlocal : ∀ o : orbitRel.Quotient H X, 2 ≤ Nat.card o.orbit →
      p * (Nat.card {x : o.orbit // g • x = x} + 1) ≤ C * Nat.card {x : o.orbit // g • x ≠ x}) :
    p * ((g : Perm X).supportᶜ.card + k) ≤ C * (g : Perm X).support.card := by
  classical
  have hfixed : Nat.card (fixedPoints H X) = 1 := by
    have hs : fixedPoints H X = (↑(Sᶜ) : Set X) := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_compl, hcover, not_not]
    rw [hs, hcompl, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_singleton]
  obtain ⟨hf, hm⟩ := card_smul_fixed_and_moved_eq_support g
  have hbudget := mul_card_fixed_add_slack_le_of_orbitwise (X := X) (slack := 1) g hlocal
  rw [hf, hm, hfixed, Nat.mul_one, Nat.one_mul, ← terminalNontrivialOrbits] at hbudget
  have hterm := (Nat.mul_le_mul_left p
    (Nat.add_le_add_left hk (g : Perm X).supportᶜ.card)).trans hbudget
  rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one, Nat.add_comm p] at hterm
  exact Nat.le_of_add_le_add_right hterm

/-- A nonempty terminal set leaves enough orbitwise slack to pay for
the point outside the terminal set. -/
theorem terminal_mul_card_support_compl_le_of_orbitwise {X : Type*}
    [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)} [Fintype (orbitRel.Quotient H X)]
    (g : H) {S : Finset X} {a : X} (hcompl : Sᶜ = {a})
    (hcover : ∀ x, x ∈ S ↔ x ∉ fixedPoints H X) (hS : S.Nonempty) {p C : ℕ}
    (hlocal : ∀ o : orbitRel.Quotient H X, 2 ≤ Nat.card o.orbit →
      p * (Nat.card {x : o.orbit // g • x = x} + 1) ≤ C * Nat.card {x : o.orbit // g • x ≠ x}) :
    p * (g : Perm X).supportᶜ.card ≤ C * (g : Perm X).support.card := by
  simpa only [Nat.add_zero] using terminal_mul_card_support_compl_add_slack_le_of_orbitwise
    (k := 0) g hcompl hcover (one_le_card_terminalNontrivialOrbits_of_nonempty hcover hS) hlocal

/-- If no orbit equals the nonempty terminal set, a second nontrivial
orbit supplies one unit of slack for the ambient fixed-point bound. -/
theorem terminal_mul_card_support_compl_add_one_le_of_orbitwise {X : Type*}
    [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)} [Fintype (orbitRel.Quotient H X)]
    (g : H) {S : Finset X} {a : X} (hcompl : Sᶜ = {a})
    (hcover : ∀ x, x ∈ S ↔ x ∉ fixedPoints H X) (hS : S.Nonempty)
    (hno : ∀ x ∈ S, orbit H x ≠ (S : Set X)) {p C : ℕ}
    (hlocal : ∀ o : orbitRel.Quotient H X, 2 ≤ Nat.card o.orbit →
      p * (Nat.card {x : o.orbit // g • x = x} + 1) ≤ C * Nat.card {x : o.orbit // g • x ≠ x}) :
    p * ((g : Perm X).supportᶜ.card + 1) ≤ C * (g : Perm X).support.card :=
  terminal_mul_card_support_compl_add_slack_le_of_orbitwise (k := 1) g hcompl hcover
    ((two_le_card_terminalNontrivialOrbits_iff hcover hS).mpr hno) hlocal

end Erdos1163

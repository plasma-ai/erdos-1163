module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Derangements and cycle covers of transitive actions

A finite transitive action on at least two points has an element without fixed points
(`exists_smul_derangement`). The cycles of a fixed-point-free permutation of `I` are covered by its
powers applied to `⌊|I|/2⌋` seeds (`derangement_cycle_cover`), so a nontrivial finite transitive
action has one element `q` and at most `|I|/2` seeds whose `q`-orbits cover all points
(`exists_cycle_cover_of_pretransitive`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

/-- In a nontrivial finite transitive action, the fixed points of the
identity force some element to have no fixed points. -/
theorem exists_smul_derangement {G I : Type*} [Group G] [Finite G] [Finite I]
    [MulAction G I] [IsPretransitive G I] (hI : 2 ≤ Nat.card I) :
    ∃ g : G, ∀ i : I, g • i ≠ i := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype I := Fintype.ofFinite I
  let : Nonempty I := Finite.card_pos_iff.mp (by omega : 0 < Nat.card I)
  let O := orbitRel.Quotient G I
  let : Unique O := ((pretransitive_iff_unique_quotient_of_nonempty G I).mp inferInstance).some
  let F (g : G) := fixedBy I g
  let : ∀ g : G, Fintype (F g) := fun _ => Fintype.ofFinite _
  by_contra! h
  have hn (g : G) : 1 ≤ Fintype.card (F g) :=
    Fintype.card_pos_iff.mpr (let ⟨i,hi⟩ := h g; ⟨⟨i,hi⟩⟩)
  let e : F 1 ≃ I := {
    toFun := Subtype.val
    invFun i := ⟨i,one_smul G i⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h1 : 1 < Fintype.card (F 1) := by
    rw [Fintype.card_congr e,Fintype.card_eq_nat_card]
    omega
  have hs := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : G => 1)
    (g := fun g => Fintype.card (F g)) (fun g _ => hn g) ⟨1,Finset.mem_univ _,h1⟩
  have hb := sum_card_fixedBy_eq_card_orbits_mul_card_group G I
  change (∑ g : G, Fintype.card (F g)) = Fintype.card O * Fintype.card G at hb
  rw [hb, Fintype.card_unique,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  exact (lt_irrefl _ hs).elim

/-- A fixed-point-free permutation admits a cycle cover with one seed for
each cycle and at most half as many seeds as points. -/
theorem derangement_cycle_cover {I : Type*} [Fintype I]
    (σ : Perm I) (hσ : ∀ i, σ i ≠ i) :
    ∃ seeds : Fin (Nat.card I/2) → I, ∀ i, ∃ j : Fin (Nat.card I/2), ∃ n : ℕ, (σ^n) (seeds j) = i := by
  classical
  let C := σ.cycleFactorsFinset
  have hC : Fintype.card C ≤ Nat.card I/2 := by
    have h := Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 2)
      (fun _ hn => Perm.two_le_of_mem_cycleType hn)
    rw [nsmul_eq_mul] at h
    have hh := σ.sum_cycleType_le
    have hc : σ.cycleType.card = Fintype.card C := by
      rw [Perm.cycleType_def,Multiset.card_map,Fintype.card_coe]
      rfl
    rw [hc] at h
    change Fintype.card C * 2 ≤ σ.cycleType.sum at h

    rw [Fintype.card_eq_nat_card] at hh
    omega
  have seed_exists (c : C) : ∃ i, i ∈ (c.val : Perm I).support :=
    (Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
  let seed (c : C) : I := (seed_exists c).choose
  have hcover (i : I) : ∃ c : C, ∃ n : ℕ, (σ^n) (seed c) = i := by
    let c : C := ⟨σ.cycleOf i,Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr (hσ i))⟩
    have hmem := (seed_exists c).choose_spec
    change seed c ∈ (σ.cycleOf i).support at hmem
    have hsame : σ.SameCycle i (seed c) := (Perm.mem_support_cycleOf_iff.mp hmem).1
    obtain ⟨n,_,_,hn⟩ := hsame.symm.exists_pow_eq σ
    exact ⟨c,n,hn⟩
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨fun j => False.elim (Nat.not_lt_zero j.val (by simpa [Nat.card_of_isEmpty] using j.isLt)),fun i => isEmptyElim i⟩
  | inr h =>
    let e := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb hC)
    let seeds := Function.extend e seed (fun _ => Classical.choice h)
    refine ⟨seeds,fun i => ?_⟩
    obtain ⟨c,n,hn⟩ := hcover i
    exact ⟨e c,n,by simpa only [seeds,e.injective.extend_apply] using hn⟩

/-- A nontrivial finite transitive block action admits a single group element
and at most half as many cyclic seeds as original blocks. -/
theorem exists_cycle_cover_of_pretransitive {Q I : Type*} [Group Q] [Finite Q] [Finite I]
    [MulAction Q I] [IsPretransitive Q I] (hI : 2 ≤ Nat.card I) :
    ∃ q : Q, ∃ r : ℕ, r ≤ Nat.card I / 2 ∧ ∃ seeds : Fin r → I,
      ∀ i : I, ∃ j : Fin r, ∃ n : ℕ, q^n • seeds j = i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨q,hq⟩ := exists_smul_derangement (G := Q) hI
  let σ := MulAction.toPermHom Q I q
  obtain ⟨seeds,hcover⟩ := derangement_cycle_cover σ hq
  refine ⟨q,Nat.card I/2,le_rfl,seeds,fun i => ?_⟩
  obtain ⟨j,n,hn⟩ := hcover i
  refine ⟨j,n,?_⟩
  change (MulAction.toPermHom Q I (q^n)) (seeds j) = i
  rw [map_pow]
  exact hn

end Erdos1162

/-- info: 'Erdos1162.exists_cycle_cover_of_pretransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_cycle_cover_of_pretransitive

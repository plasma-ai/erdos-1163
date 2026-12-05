module

public import Erdos1162.SylowBlockOrbits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ternary cycle seeds for transitive actions on six points

In a transitive action of a finite group on six points, a Sylow `3`-subgroup has two orbits of three
points each (`sylow_three_orbit_card_of_card_six`, `sylow_three_orbit_count_of_card_six`). Hence
some element `g` and two seed points reach every point as `g^n` applied to a seed
(`exists_two_ternary_cycle_seeds_of_card_six`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

private theorem eq_three_of_three_power {m : ℕ} (h₀ : 1 < m) (h₁ : m < 9)
    (h : ∃ n : ℕ, m = 3^n) : m = 3 := by
  obtain ⟨n,rfl⟩ := h
  cases n with
  | zero => simp at h₀
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have h₂ := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ n.succ.succ by omega)
      omega

variable {G I : Type*} [Group G] [Finite G] [Finite I] [MulAction G I]

/-- A Sylow three subgroup has three points in each orbit of a transitive
action on six points. -/
theorem sylow_three_orbit_card_of_card_six [MulAction.IsPretransitive G I]
    (P : Sylow 3 G) (hI : Nat.card I = 6) (i : I) : Nat.card (MulAction.orbit P i) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3^1 ∣ Nat.card I := hI ▸ (by decide : 3^1 ∣ 6)
  have hlo := prime_pow_le_card_orbit_of_sylow P hd i
  have hhi : Nat.card (MulAction.orbit P i) ≤ Nat.card I :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact eq_three_of_three_power (by omega) (by omega) (P.isPGroup'.card_orbit i)

/-- The points are exhausted by the two three-point Sylow orbits. -/
theorem sylow_three_orbit_count_of_card_six [MulAction.IsPretransitive G I]
    (P : Sylow 3 G) (hI : Nat.card I = 6) : Nat.card (MulAction.orbitRel.Quotient P I) = 2 := by
  classical
  let O := MulAction.orbitRel.Quotient P I
  let : Fintype O := Fintype.ofFinite O
  have h : 6 = Nat.card O * 3 := by
    calc
      6 = Nat.card I := hI.symm
      _ = Nat.card (Σ o : O, MulAction.orbit P o.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbits P I)
      _ = ∑ o : O, Nat.card (MulAction.orbit P o.out) := Nat.card_sigma
      _ = Nat.card O * 3 := by
        simp only [sylow_three_orbit_card_of_card_six P hI,Finset.sum_const,Finset.card_univ,
          Nat.nsmul_eq_mul,Fintype.card_eq_nat_card]
  change Nat.card O = 2
  omega

private theorem exists_moving_both {P X : Type*} [Group P] [MulAction P X]
    {x y : X} (h₀ : ∃ a : P, a • x ≠ x) (h₁ : ∃ b : P, b • y ≠ y) :
    ∃ a : P, a • x ≠ x ∧ a • y ≠ y := by
  obtain ⟨a,ha⟩ := h₀
  obtain ⟨b,hb⟩ := h₁
  by_cases hay : a • y = y
  · by_cases hbx : b • x = x
    · refine ⟨a*b,?_,?_⟩
      · simpa only [mul_smul,hbx] using ha
      · intro h
        apply hb
        apply smul_left_cancel a
        rw [← mul_smul,h,hay]
    · exact ⟨b,hbx,hb⟩
  · exact ⟨a,ha,hay⟩

omit [Finite G] in
private theorem exists_moving_point (P : Sylow 3 G) (x : I)
    (hcard : Nat.card (MulAction.orbit P x) = 3) : ∃ a : P, a • x ≠ x := by
  let : Nontrivial (MulAction.orbit P x) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]
    decide)
  let x₀ : MulAction.orbit P x := ⟨x,MulAction.mem_orbit_self x⟩
  obtain ⟨y,hy⟩ := exists_ne x₀
  obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp y.property
  exact ⟨a,fun h => hy (Subtype.ext (ha.symm.trans h))⟩

private theorem exists_power_smul_eq (P : Sylow 3 G) (a : P) (x : I)
    (hcard : Nat.card (MulAction.orbit P x) = 3) (ha : a • x ≠ x)
    {y : I} (hy : y ∈ MulAction.orbit P x) : ∃ n : ℕ, a^n • x = y := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Z := Subgroup.zpowers a
  let f : MulAction.orbit Z x → MulAction.orbit P x := fun z => ⟨z.val,by
    obtain ⟨v,hv⟩ := MulAction.mem_orbit_iff.mp z.property
    exact ⟨v.val,hv⟩⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : MulAction.orbit P x => z.val) h)
  have hbound := Nat.card_le_card_of_injective f hf
  let x₀ : MulAction.orbit Z x := ⟨x,MulAction.mem_orbit_self x⟩
  let x₁ : MulAction.orbit Z x := ⟨a • x,⟨⟨a,Subgroup.mem_zpowers a⟩,rfl⟩⟩
  let : Nontrivial (MulAction.orbit Z x) := ⟨⟨x₁,x₀,fun h => ha (congrArg Subtype.val h)⟩⟩
  have hZ : Nat.card (MulAction.orbit Z x) = 3 := eq_three_of_three_power
    Finite.one_lt_card (by omega) ((P.isPGroup'.to_subgroup Z).card_orbit x)
  have hsurj := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf,hZ.trans hcard.symm⟩).2
  obtain ⟨z,hz⟩ := hsurj ⟨y,hy⟩
  obtain ⟨v,hv⟩ := MulAction.mem_orbit_iff.mp z.property
  obtain ⟨n,hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr v.property)
  refine ⟨n,?_⟩
  rw [hn]
  exact hv.trans (congrArg Subtype.val hz)

/-- A transitive action on six points has an element whose powers run
through the points from two chosen seeds. -/
theorem exists_two_ternary_cycle_seeds_of_card_six
    (G I : Type*) [Group G] [Finite G] [Finite I] [MulAction G I]
    [MulAction.IsPretransitive G I] (hI : Nat.card I = 6) :
    ∃ g : G, ∃ seeds : Fin 2 → I, ∀ i, ∃ j : Fin 2, ∃ n : ℕ, g^n • seeds j = i := by
  classical
  let P : Sylow 3 G := Classical.choice inferInstance
  let O := MulAction.orbitRel.Quotient P I
  let e : O ≃ Fin 2 := Finite.equivFinOfCardEq (sylow_three_orbit_count_of_card_six P hI)
  let s (j : Fin 2) : I := (e.symm j).out
  have hcard := sylow_three_orbit_card_of_card_six P hI
  obtain ⟨a,h₀,h₁⟩ := exists_moving_both
    (exists_moving_point P (s 0) (hcard (s 0))) (exists_moving_point P (s 1) (hcard (s 1)))
  have hmove (j : Fin 2) : a • s j ≠ s j := by
    fin_cases j
    · exact h₀
    · exact h₁
  refine ⟨a.val,s,fun i => ?_⟩
  let j := e (Quotient.mk'' i)
  have hi : i ∈ MulAction.orbit P (s j) := by
    change i ∈ MulAction.orbit P (e.symm j).out
    rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq']
    exact MulAction.orbitRel.Quotient.mem_orbit.mpr (e.symm_apply_apply _).symm
  obtain ⟨n,hn⟩ := exists_power_smul_eq P a (s j) (hcard _) (hmove j) hi
  exact ⟨j,n,hn⟩

end Erdos1162

/-- info: 'Erdos1162.exists_two_ternary_cycle_seeds_of_card_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_two_ternary_cycle_seeds_of_card_six

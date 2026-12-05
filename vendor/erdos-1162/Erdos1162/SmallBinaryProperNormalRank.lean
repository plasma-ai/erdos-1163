module

public import Erdos1162.BinarySmallOrderStructure
public import Erdos1162.DegreeEightTwoGroupExcess
import Erdos1162.DegreeEightOrdinaryRank
import Erdos1162.RelativeBurnsideExact
public import Erdos1162.PermutationSylow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proper normal ranks at small binary degrees

The four-point estimate uses the size of the relative commutator-square
subgroup. The eight-point estimate uses the checked classification of
normal generation in the original action.
-/

set_option autoImplicit false

@[expose] public section

namespace Erdos1162

open Equiv
open scoped Classical commutatorElement

private theorem proper_card_le_half {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    (hproper : N ≠ ⊤) (k : ℕ) (hc : Nat.card G ≤ 2*k) : Nat.card N ≤ k := by
  have hi := N.one_lt_index_of_ne_top hproper
  have h := (Nat.mul_le_mul_right (Nat.card N) hi).trans_eq N.index_mul_card
  omega

private theorem normalGen_le_of_card_le_pow {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] {k : ℕ} (hc : Nat.card N ≤ 2^k) :
    normalGenerationNumber N ≤ k := by
  apply normalGen_le_of_relativeBurnside_relIndex hG N
  have h := (Subgroup.normalClosure (relativeBurnsideDefects N)).relIndex_dvd_card N
  exact (Nat.le_of_dvd Nat.card_pos h).trans hc

private theorem card_le_degree_of_central_subgroup_filling_degree
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    [MulAction.IsPretransitive G X] (N : Subgroup G) (hN : N ≤ Subgroup.center G)
    (x : X) (hc : Nat.card X ≤ Nat.card N) : Nat.card G ≤ Nat.card X := by
  let e : N → X := fun a => (a : G) • x
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G x y
    rw [← mul_smul, ← mul_smul,
      ← Subgroup.mem_center_iff.mp (hN a.property) g,
      ← Subgroup.mem_center_iff.mp (hN b.property) g, mul_smul, mul_smul]
    exact congrArg (g • ·) hab
  have hes : Function.Surjective e :=
    ((Nat.bijective_iff_injective_and_card e).mpr
      ⟨he, le_antisymm (Nat.card_le_card_of_injective e he) hc⟩).2
  let q : G → X := fun g => g • x
  apply Nat.card_le_card_of_injective q
  intro a b hab
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨g,rfl⟩ := hes y
  change a • ((g : G) • x) = b • ((g : G) • x)
  rw [← mul_smul, ← mul_smul,
    Subgroup.mem_center_iff.mp (hN g.property) a,
    Subgroup.mem_center_iff.mp (hN g.property) b, mul_smul, mul_smul]
  exact congrArg ((g : G) • ·) hab

/-- A proper normal subgroup of size at most the degree of a faithful
transitive binary action of degree `2^k` needs fewer than `k` normal generators. -/
theorem normalGenerationNumber_lt_of_proper_of_card_le_degree
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    [MulAction.IsPretransitive G X] (hG : IsPGroup 2 G) (k : ℕ) (hX : Nat.card X = 2^k)
    (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) (hcard : Nat.card N ≤ Nat.card X) :
    normalGenerationNumber N < k := by
  by_contra! hr
  let D := relativeBurnsideDenominator N
  have hindex : Nat.card X ≤ D.relIndex N := by
    change Nat.card X ≤ (relativeBurnsideDenominator N).relIndex N
    rw [hX,relativeBurnside_relIndex_eq_pow_normalGen hG N]
    exact Nat.pow_le_pow_right (by decide) hr
  have hmul := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr (relativeBurnsideDenominator_le N)] at hmul
  have hpos : 0 < Nat.card X := hX ▸ (by positivity : 0 < 2^k)
  have hD : Nat.card D ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [Nat.mul_one]
    exact ((Nat.mul_le_mul_right (Nat.card D) hindex).trans_eq hmul).trans hcard
  have hcenter : N ≤ Subgroup.center G := by
    by_contra h
    have htwo : 2 ≤ Nat.card D := two_le_relativeBurnside_card_of_not_le_center N h
    omega
  have hfill : Nat.card X ≤ Nat.card N :=
    hindex.trans (Nat.le_of_dvd Nat.card_pos (D.relIndex_dvd_card N))
  let x : X := Classical.choice (Nat.card_pos_iff.mp hpos).1
  have hGcard := card_le_degree_of_central_subgroup_filling_degree N hcenter x hfill
  apply hproper
  apply Subgroup.eq_of_le_of_card_ge le_top
  rw [Subgroup.card_top]
  exact hGcard.trans hfill

/-- A proper normal subgroup of an actual four-point transitive binary
permutation group needs at most one ambient normal generator. -/
theorem degreeFour_proper_normalGen_le_one
    (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 4)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) :
    normalGenerationNumber N ≤ 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P,hP⟩ := hG.exists_le_sylow
  have hcardP : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    decide +kernel
  have hcard : Nat.card G ≤ 8 := (Subgroup.card_le_of_le hP).trans_eq hcardP
  have hN4 : Nat.card N ≤ 4 := proper_card_le_half N hproper 4 hcard
  have h := normalGenerationNumber_lt_of_proper_of_card_le_degree (X := Fin 4) hG 2 (by rw [Nat.card_fin]; decide) N hproper (by simpa only [Nat.card_fin] using hN4)
  omega

/-- In an actual group of order thirty-two and degree eight, a proper normal
subgroup that needs three normal generators has index two. -/
theorem degreeEight_large_proper_normal_index_two
    (G : Subgroup (Perm (Fin 8))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 8)] (hcard : Nat.card G = 32)
    (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) (hr : 3 ≤ normalGenerationNumber N) : N.index = 2 := by
  have hN : 8 < Nat.card N := by
    by_contra! hn
    have h := normalGenerationNumber_lt_of_proper_of_card_le_degree (X := Fin 8) hG 3 (by rw [Nat.card_fin]; decide) N hproper (by simpa only [Nat.card_fin] using hn)
    omega
  have hind := N.one_lt_index_of_ne_top hproper
  have hmul := N.index_mul_card
  rw [hcard] at hmul
  obtain ⟨j,hj⟩ := hG.index N
  have hI : N.index < 4 := by nlinarith
  have hjlt : j < 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hj ▸ hI)
  have hj0 : j ≠ 0 := by
    intro h
    rw [h,pow_zero] at hj
    exact (not_lt_of_ge hj.le) hind
  have hj1 : j = 1 := by omega
  simpa only [hj1,pow_one] using hj

/-- A proper normal subgroup of an actual eight-point transitive binary
permutation group needs at most three ambient normal generators. -/
theorem degreeEight_proper_normalGen_le_three
    (G : Subgroup (Perm (Fin 8))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 8)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) :
    normalGenerationNumber N ≤ 3 :=
  (degreeEight_normalGen_le_three_or_conj_finBlock G hG N).resolve_right
    (fun h => hproper h.1)

private theorem degree_le_two_or_eq_four_or_eq_eight {n : ℕ} (hn : n ≤ 8)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] : n ≤ 2 ∨ n = 4 ∨ n = 8 := by
  by_cases hn2 : n ≤ 2
  · exact Or.inl hn2
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k,hk⟩ := hG.card_orbit (⟨0,by omega⟩ : Fin n)
    rw [MulAction.orbit_eq_univ,Nat.card_univ,Nat.card_fin] at hk
    have hku : k ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hk ▸ hn)
    have hkl : 2 ≤ k := by
      by_contra! hlt
      have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show k ≤ 1 by omega)
      rw [← hk,pow_one] at he
      contradiction
    interval_cases k <;> norm_num at hk <;> tauto

private theorem smallBinary_proper_normalGen_eq_zero {n : ℕ} (hn : n ≤ 2)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) : normalGenerationNumber N = 0 := by
  have hc : Nat.card G ≤ 2 := by
    have h := Subgroup.card_le_card_group G
    rw [Nat.card_perm,Nat.card_fin] at h
    interval_cases n <;> norm_num at h ⊢ <;> omega
  have hN := proper_card_le_half N hproper 1 hc
  exact Nat.eq_zero_of_le_zero (normalGen_le_of_card_le_pow hG N (k := 0) (by simpa using hN))

namespace BinaryNormalF

/-- A proper normal subgroup costs a quarter of the degree through degree
eight, provided the eight-point action has no excess two. -/
theorem smallBinary_proper_normal_price_quarter {n : ℕ} (hn : n ≤ 8)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤)
    (hexception : n = 8 → ¬HasExcess G n 2) : (normalGenerationNumber N : ℝ) ≤ (n : ℝ)/4 := by
  rcases degree_le_two_or_eq_four_or_eq_eight hn G hG with hn2 | rfl | rfl
  · rw [smallBinary_proper_normalGen_eq_zero hn2 G hG N hproper, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg n) (by norm_num)
  · have hb := degreeFour_proper_normalGen_le_one G hG N hproper
    norm_num
    exact_mod_cast hb
  · by_contra! hhigh
    have hGt (x y : Fin 8) : ∃ g ∈ G, g x = y := by
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G x y
      exact ⟨g.val,g.property,hg⟩
    norm_num at hhigh
    rcases hasExcess_one_or_hasExcess_two_of_degree_eight hG hGt N hhigh with hExcess | hExcess
    · exact hproper (eq_top_of_hasExcess_one_of_degree_eight hG hGt hExcess N hhigh)
    · exact hexception rfl hExcess

end BinaryNormalF

/-- A proper normal subgroup costs at most three eighths of the degree
through degree eight. -/
theorem smallBinary_proper_normal_price {n : ℕ} (hn : n ≤ 8)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) :
    (normalGenerationNumber N : ℝ) ≤ (3/8 : ℝ)*n := by
  rcases degree_le_two_or_eq_four_or_eq_eight hn G hG with hn2 | rfl | rfl
  · rw [smallBinary_proper_normalGen_eq_zero hn2 G hG N hproper, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg n)
  · have hb := degreeFour_proper_normalGen_le_one G hG N hproper
    have hR : (normalGenerationNumber N : ℝ) ≤ 1 := by exact_mod_cast hb
    linarith
  · have hb := degreeEight_proper_normalGen_le_three G hG N hproper
    have hR : (normalGenerationNumber N : ℝ) ≤ 3 := by exact_mod_cast hb
    linarith

/-- info: 'Erdos1162.degreeFour_proper_normalGen_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeFour_proper_normalGen_le_one

/-- info: 'Erdos1162.degreeEight_large_proper_normal_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeEight_large_proper_normal_index_two

/-- info: 'Erdos1162.smallBinary_proper_normal_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallBinary_proper_normal_price

/-- info: 'Erdos1162.BinaryNormalF.smallBinary_proper_normal_price_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryNormalF.smallBinary_proper_normal_price_quarter

end Erdos1162

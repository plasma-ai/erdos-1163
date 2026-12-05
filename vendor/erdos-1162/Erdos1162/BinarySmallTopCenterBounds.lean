module

public import Erdos1162.BinarySmallOrderStructure
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic

/-!
# Center bounds for small binary groups

With central commutators the commutator is multiplicative in each entry and depends only on cosets
of the center, so a center of index four gives a derived subgroup of order at most two
(`card_commutator_le_two_of_index_center_eq_four`). A noncommutative 2-group has a center of order
at most four if its order is at most 32 and its abelianization has order at most 8
(`card_center_le_4_of_card_le_32`), at most sixteen if its order is at most 128 and its
abelianization has order 32 (`card_center_le_16_of_card_le_128`), and of order at most half that of
its abelianization if its derived subgroup has order at most four
(`two_mul_card_center_le_card_abelianization`).
-/

public section

open scoped commutatorElement

namespace Erdos1162

variable {G : Type*} [Group G] [Finite G]

section CentralCommutators

omit [Finite G]

variable (hcen : commutator G ≤ Subgroup.center G)
include hcen

private theorem commutatorElement_mem_center (x y : G) : ⁅x, y⁆ ∈ Subgroup.center G :=
  hcen (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

/-- With central commutators, the commutator is multiplicative in its second entry. -/
private theorem commutatorElement_mul_right_of_central (x y w : G) :
    ⁅x, y * w⁆ = ⁅x, y⁆ * ⁅x, w⁆ := by
  have hsplit : ⁅x, y * w⁆ = ⁅x, y⁆ * (y * ⁅x, w⁆ * y⁻¹) := by
    simp only [commutatorElement_def]
    group
  have hconj : y * ⁅x, w⁆ * y⁻¹ = ⁅x, w⁆ := by
    rw [Subgroup.mem_center_iff.mp (commutatorElement_mem_center hcen x w) y,
      mul_inv_cancel_right]
  rw [hsplit, hconj]

/-- With central commutators, the commutator is multiplicative in its first entry. -/
private theorem commutatorElement_mul_left_of_central (x y w : G) :
    ⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆ := by
  rw [← commutatorElement_inv, commutatorElement_mul_right_of_central hcen, mul_inv_rev,
    commutatorElement_inv, commutatorElement_inv]
  exact Subgroup.mem_center_iff.mp (commutatorElement_mem_center hcen x w) ⁅y, w⁆

/-- With central commutators, a commutator only sees the cosets of the center. -/
private theorem commutatorElement_eq_of_center_cosets {x x' y y' : G}
    (hx : (x : G ⧸ Subgroup.center G) = x') (hy : (y : G ⧸ Subgroup.center G) = y') :
    ⁅x, y⁆ = ⁅x', y'⁆ := by
  have hz : ∀ z ∈ Subgroup.center G, ∀ v : G, ⁅z, v⁆ = 1 ∧ ⁅v, z⁆ = 1 := by
    intro z hz v
    have hzv := Subgroup.mem_center_iff.mp hz v
    exact ⟨commutatorElement_eq_one_iff_mul_comm.mpr hzv.symm,
      commutatorElement_eq_one_iff_mul_comm.mpr hzv⟩
  obtain ⟨z, hzc, rfl⟩ : ∃ z ∈ Subgroup.center G, x' = x * z :=
    ⟨x⁻¹ * x', QuotientGroup.eq.mp hx, (mul_inv_cancel_left x x').symm⟩
  obtain ⟨z', hzc', rfl⟩ : ∃ z ∈ Subgroup.center G, y' = y * z :=
    ⟨y⁻¹ * y', QuotientGroup.eq.mp hy, (mul_inv_cancel_left y y').symm⟩
  rw [commutatorElement_mul_left_of_central hcen x z, (hz z hzc _).1, mul_one,
    commutatorElement_mul_right_of_central hcen x y z', (hz z' hzc' x).2, mul_one]

end CentralCommutators

/-- If the center has index four, the quotient by the center is a Klein four-group. -/
private theorem isKleinFour_of_index_center_eq_four (hidx : (Subgroup.center G).index = 4)
    (hnc : ¬ IsMulCommutative G) : IsKleinFour (G ⧸ Subgroup.center G) := by
  have hcard : Nat.card (G ⧸ Subgroup.center G) = 4 := hidx
  have hsq : ∀ q : G ⧸ Subgroup.center G, orderOf q ∣ 2 := by
    intro q
    have hdvd : orderOf q ∣ 4 := hcard ▸ orderOf_dvd_natCard q
    have hne : orderOf q ≠ 4 := by
      intro hq
      have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_orderOf_eq_card q (hcard ▸ hq)
      exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G)
    have hle : orderOf q ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : orderOf q <;> simp_all
  have : Nontrivial (G ⧸ Subgroup.center G) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    norm_num
  refine ⟨hcard, ?_⟩
  have hdvd : Monoid.exponent (G ⧸ Subgroup.center G) ∣ 2 := Monoid.exponent_dvd.mpr hsq
  have hgt := Monoid.one_lt_exponent (G := G ⧸ Subgroup.center G)
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- A finite group whose center has index four has a commutator subgroup of order at most
two. -/
theorem card_commutator_le_two_of_index_center_eq_four
    (hidx : (Subgroup.center G).index = 4) (hnc : ¬ IsMulCommutative G) :
    Nat.card (commutator G) ≤ 2 := by
  classical
  have hK := isKleinFour_of_index_center_eq_four hidx hnc
  have hcen : commutator G ≤ Subgroup.center G :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp IsKleinFour.isMulCommutative
  obtain ⟨a, b, hab⟩ : ∃ a b : G, a * b ≠ b * a := by
    by_contra! hall
    exact hnc ⟨⟨hall⟩⟩
  set c := ⁅a, b⁆ with hc
  have hc1 : c ≠ 1 := fun h => hab (commutatorElement_eq_one_iff_mul_comm.mp h)
  -- Every element lies over `1`, `a`, `b` or `a * b`.
  have hcos : ∀ u : G, ∃ w ∈ ({1, a, b, a * b} : Set G),
      (u : G ⧸ Subgroup.center G) = w := by
    have ha : (a : G ⧸ Subgroup.center G) ≠ 1 := by
      intro h
      apply hc1
      rw [hc, commutatorElement_eq_of_center_cosets hcen (x' := 1) h rfl,
        commutatorElement_one_left]
    have hb : (b : G ⧸ Subgroup.center G) ≠ 1 := by
      intro h
      apply hc1
      rw [hc, commutatorElement_eq_of_center_cosets hcen (y' := 1) rfl h,
        commutatorElement_one_right]
    have hab' : (a : G ⧸ Subgroup.center G) ≠ b := by
      intro h
      apply hc1
      rw [hc, commutatorElement_eq_of_center_cosets hcen rfl h.symm, commutatorElement_self]
    intro u
    by_cases h1 : (u : G ⧸ Subgroup.center G) = 1
    · exact ⟨1, by simp, h1⟩
    by_cases h2 : (u : G ⧸ Subgroup.center G) = a
    · exact ⟨a, by simp, h2⟩
    by_cases h3 : (u : G ⧸ Subgroup.center G) = b
    · exact ⟨b, by simp, h3⟩
    exact ⟨a * b, by simp, IsKleinFour.eq_mul_of_ne_all ha hb hab' h1 h2 h3⟩
  have hba : ⁅b, a⁆ = c⁻¹ := by rw [hc, commutatorElement_inv]
  have hall : commutator G ≤ Subgroup.zpowers c := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    obtain ⟨w, hw, hu⟩ := hcos u
    obtain ⟨w', hw', hv⟩ := hcos v
    rw [commutatorElement_eq_of_center_cosets hcen hu hv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl <;>
      simp only [commutatorElement_mul_left_of_central hcen,
        commutatorElement_mul_right_of_central hcen, commutatorElement_self,
        commutatorElement_one_left, commutatorElement_one_right, hba, ← hc, one_mul,
        mul_one, mul_inv_cancel, SetLike.mem_coe] <;>
      first
        | exact Subgroup.one_mem _
        | exact Subgroup.mem_zpowers c
        | exact Subgroup.inv_mem _ (Subgroup.mem_zpowers c)
  have hsq : c ^ 2 = 1 := by
    have hbb : ((b * b : G) : G ⧸ Subgroup.center G) = ((1 : G) : G ⧸ Subgroup.center G) :=
      IsKleinFour.mul_self (b : G ⧸ Subgroup.center G)
    rw [pow_two, hc, ← commutatorElement_mul_right_of_central hcen,
      commutatorElement_eq_of_center_cosets hcen rfl hbb, commutatorElement_one_right]
  calc Nat.card (commutator G) ≤ Nat.card (Subgroup.zpowers c) := Subgroup.card_le_of_le hall
    _ = orderOf c := Nat.card_zpowers c
    _ ≤ 2 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hsq)

/-- A power of two that is at least four and different from four is at least eight. -/
private theorem eight_le_two_pow {j : ℕ} (h4 : 4 ≤ 2 ^ j) (hne : 2 ^ j ≠ 4) :
    8 ≤ 2 ^ j := by
  rcases Nat.lt_or_ge j 3 with hj | hj
  · interval_cases j <;> simp_all
  · calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj

omit [Finite G] in
/-- The commutator subgroup and the abelianization split the order of the group. -/
private theorem card_commutator_mul_card_abelianization :
    Nat.card (commutator G) * Nat.card (Abelianization G) = Nat.card G :=
  (commutator G).card_mul_index

/-- A binary group of order at most `32` with abelianization of order at most `8` has a
center of order at most four, unless it is commutative. -/
theorem card_center_le_4_of_card_le_32
    (h2 : IsPGroup 2 G) (hle : Nat.card G ≤ 32) (hab : Nat.card (Abelianization G) ≤ 8)
    (hnc : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) ≤ 4 := by
  by_contra! hbig
  have hidx := four_le_index_center_of_not_isMulCommutative hnc
  have hsplit := (Subgroup.center G).card_mul_index
  obtain ⟨k, hk⟩ := (h2.to_subgroup (Subgroup.center G)).exists_card_eq
  have hZ8 : Nat.card (Subgroup.center G) ≤ 8 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.succ_le_of_lt h) hidx
    omega
  have hZ : Nat.card (Subgroup.center G) = 8 := by
    rw [hk] at hbig hZ8 ⊢
    have hk3 : k < 4 := by
      by_contra! h
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
      norm_num at this
      omega
    interval_cases k <;> simp_all
  rw [hZ] at hsplit
  have hidx4 : (Subgroup.center G).index = 4 := by omega
  have hcomm := card_commutator_le_two_of_index_center_eq_four hidx4 hnc
  have hprod := Nat.mul_le_mul hcomm hab
  have hG := card_commutator_mul_card_abelianization (G := G)
  omega

/-- In a noncommutative binary group whose commutator subgroup has order at most four, the
abelianization is at least twice as large as the center. -/
theorem two_mul_card_center_le_card_abelianization
    (h2 : IsPGroup 2 G) (hcomm : Nat.card (commutator G) ≤ 4)
    (hnc : ¬ IsMulCommutative G) :
    2 * Nat.card (Subgroup.center G) ≤ Nat.card (Abelianization G) := by
  have hpos : 0 < Nat.card (commutator G) := Nat.card_pos
  have hgt : 1 < Nat.card (commutator G) := by
    rw [Subgroup.one_lt_card_iff_ne_bot]
    exact fun h => hnc ((commutator_eq_bot_iff G).mp h)
  have hidx := four_le_index_center_of_not_isMulCommutative hnc
  -- The index of the center must be at least twice the order of the commutator subgroup.
  have hkey : 2 * Nat.card (commutator G) ≤ (Subgroup.center G).index := by
    obtain ⟨m, hm⟩ := (h2.to_subgroup (commutator G)).exists_card_eq
    rw [hm] at hcomm hgt ⊢
    have hm2 : m < 3 := by
      by_contra! h
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
      norm_num at this
      omega
    interval_cases m
    · omega
    · omega
    · obtain ⟨j, hj⟩ := h2.index (Subgroup.center G)
      rw [hj] at hidx ⊢
      have hne : 2 ^ j ≠ 4 := by
        intro h4
        have := card_commutator_le_two_of_index_center_eq_four (hj.trans h4) hnc
        rw [hm] at this
        norm_num at this
      have := eight_le_two_pow hidx hne
      norm_num
      omega
  have hG := card_commutator_mul_card_abelianization (G := G)
  have hsplit := (Subgroup.center G).card_mul_index
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 * Nat.card (Subgroup.center G) * Nat.card (commutator G)
      = Nat.card (Subgroup.center G) * (2 * Nat.card (commutator G)) := by ring
    _ ≤ Nat.card (Subgroup.center G) * (Subgroup.center G).index := Nat.mul_le_mul_left _ hkey
    _ = Nat.card (Abelianization G) * Nat.card (commutator G) := by
      rw [hsplit, ← hG, mul_comm]

/-- A binary group of order at most `128` with abelianization of order `32` has a center of
order at most sixteen, unless it is commutative. -/
theorem card_center_le_16_of_card_le_128
    (h2 : IsPGroup 2 G) (hle : Nat.card G ≤ 128) (hab : Nat.card (Abelianization G) = 32)
    (hnc : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) ≤ 16 := by
  have hG := card_commutator_mul_card_abelianization (G := G)
  rw [hab] at hG
  have hsmall : Nat.card (commutator G) ≤ 4 := by omega
  have := two_mul_card_center_le_card_abelianization h2 hsmall hnc
  omega

end Erdos1162

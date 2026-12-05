module

public import Erdos1162.RelativeBurnsideIndex
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic

/-!
# Centers and commutators of small binary groups

The center of a finite noncommutative group has index at least four
(`four_le_index_center_of_not_isMulCommutative`), and in a noncommutative 2-group of order at most
eight the commutator subgroup equals the center and has order two
(`commutator_eq_center_card_two_of_binary_card_le_eight`). A large relative Frattini denominator
bounds the normal generation number of a normal subgroup
(`normalGen_le_of_card_le_relativeBurnside_card`), and a noncentral normal subgroup has a nontrivial
denominator (`two_le_relativeBurnside_card_of_not_le_center`).
-/

public section

open scoped commutatorElement

namespace Erdos1162

variable {G : Type*} [Group G] [Finite G]

/-- The center of a finite noncommutative group has index at least four: the centralizer of a
noncentral element lies strictly between the center and the group. -/
theorem four_le_index_center_of_not_isMulCommutative (hnoncomm : ¬ IsMulCommutative G) :
    4 ≤ (Subgroup.center G).index := by
  obtain ⟨a,b,hab⟩ : ∃ a b : G, a * b ≠ b * a := by
    by_contra! h
    exact hnoncomm ⟨⟨h⟩⟩
  let C := Subgroup.centralizer ({a} : Set G)
  have hmul : (Subgroup.center G).relIndex C * C.index = (Subgroup.center G).index :=
    Subgroup.relIndex_mul_index (Subgroup.center_le_centralizer _)
  have hne : (Subgroup.center G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hrel : (Subgroup.center G).relIndex C ≠ 1 := fun h =>
    hab (Subgroup.mem_center_iff.mp
      (Subgroup.relIndex_eq_one.mp h (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) b).symm
  have hidx : C.index ≠ 1 := fun h => by
    have hb : b ∈ C := by
      rw [Subgroup.index_eq_one.mp h]
      exact Subgroup.mem_top b
    exact hab (Subgroup.mem_centralizer_singleton_iff.mp hb).symm
  have h₁ : 2 ≤ (Subgroup.center G).relIndex C := by
    have := left_ne_zero_of_mul (hmul.symm ▸ hne)
    omega
  have h₂ : 2 ≤ C.index := by
    have := right_ne_zero_of_mul (hmul.symm ▸ hne)
    omega
  rw [← hmul]
  exact Nat.mul_le_mul h₁ h₂

/-- In a noncommutative binary group of order at most eight, the center and
commutator subgroup coincide and have order two. -/
theorem commutator_eq_center_card_two_of_binary_card_le_eight (hG : IsPGroup 2 G)
    (hcard : Nat.card G ≤ 8) (hnoncomm : ¬ IsMulCommutative G) :
    commutator G = Subgroup.center G ∧ Nat.card (Subgroup.center G) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Nontrivial G := by
    by_contra! h
    exact hnoncomm (IsMulCommutative.of_comm fun _ _ => Subsingleton.elim _ _)
  let : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  have hz : 2 ≤ Nat.card (Subgroup.center G) := Finite.one_lt_card
  have hidx := four_le_index_center_of_not_isMulCommutative hnoncomm
  have hmul := (Subgroup.center G).card_mul_index
  have hlow := Nat.mul_le_mul_right (Subgroup.center G).index hz
  rw [hmul] at hlow
  have heq : (Subgroup.center G).index = 4 := by omega
  rw [heq] at hmul
  have hzcard : Nat.card (Subgroup.center G) = 2 := by omega
  have hQ : IsMulCommutative (G ⧸ Subgroup.center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) heq
  have hc : commutator G ≤ Subgroup.center G :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ
  have hne : commutator G ≠ ⊥ := fun he => hnoncomm ((commutator_eq_bot_iff G).mp he)
  have htwo : 2 ≤ Nat.card (commutator G) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
  exact ⟨Subgroup.eq_of_le_of_card_ge hc (hzcard ▸ htwo),hzcard⟩

/-- A subgroup with a large enough relative Frattini denominator has few ambient normal generators. -/
theorem normalGen_le_of_card_le_relativeBurnside_card {K : Type} [Group K] [Finite K]
    (hG : IsPGroup 2 K) (N : Subgroup K) [N.Normal] {k : ℕ}
    (hcard : Nat.card N ≤ 2^k * Nat.card (Subgroup.normalClosure (relativeBurnsideDefects N))) :
    normalGenerationNumber N ≤ k := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hDN : D ≤ N := Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  have hidx := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr hDN] at hidx
  apply normalGen_le_of_relativeBurnside_relIndex hG N
  exact Nat.le_of_mul_le_mul_right (hidx.trans_le hcard) Nat.card_pos

/-- A noncentral normal subgroup has a nontrivial relative Frattini denominator. -/
theorem two_le_relativeBurnside_card_of_not_le_center
    (N : Subgroup G) (hN : ¬ N ≤ Subgroup.center G) :
    2 ≤ Nat.card (Subgroup.normalClosure (relativeBurnsideDefects N)) := by
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  have hcomm : ⁅(⊤ : Subgroup G),N⁆ ≤ D := by
    apply Subgroup.commutator_le.mpr
    intro g _ n hn
    exact Subgroup.subset_normalClosure (Or.inl ⟨⟨g,⟨n,hn⟩⟩,rfl⟩)
  apply (Subgroup.one_lt_card_iff_ne_bot D).mpr
  intro hD
  exact hN (Subgroup.commutator_top_left_eq_bot_iff_le_center.mp (le_bot_iff.mp (hD ▸ hcomm)))

/-- info: 'Erdos1162.commutator_eq_center_card_two_of_binary_card_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commutator_eq_center_card_two_of_binary_card_le_eight

end Erdos1162

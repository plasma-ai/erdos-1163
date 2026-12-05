module

public import Mathlib.GroupTheory.PGroup
public import Erdos1162.SubgroupGrowth
import Mathlib.Tactic.ByContra

/-!
# Generating tuples of p-groups

In a group of order `p^b` every strict subgroup inclusion has index at least `p`
(`subgroupGrowth_of_prime_power`), and there are at least `p^(b(b-1))` ordered `b`-tuples generating
the group (`generatingTuples_card_lower`).
-/

@[expose] public section

namespace Erdos1162

variable {G : Type*} [Group G] [Finite G] {p b : ℕ}

omit [Finite G] in
private lemma subgroup_card_power (hp : p.Prime) (hG : Nat.card G = p ^ b) (A : Subgroup G) :
    ∃ c ≤ b, Nat.card A = p ^ c := by
  apply (Nat.dvd_prime_pow hp).1
  rw [← hG]
  exact A.card_subgroup_dvd_card

/-- In a finite `p`-group a strict subgroup inclusion has index at least `p`. -/
theorem subgroupGrowth_of_prime_power (hp : p.Prime) (hG : Nat.card G = p ^ b) :
    SubgroupGrowth G p := by
  intro A B h
  obtain ⟨a, _, ha⟩ := subgroup_card_power hp hG A
  obtain ⟨b', _, hb⟩ := subgroup_card_power hp hG B
  have hh : Nat.card A < Nat.card B := lt_of_not_ge fun hba =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le hba)
  have hab : a < b' := by
    by_contra! hba
    exact (not_le_of_gt hh) (by rw [ha, hb]; exact Nat.pow_le_pow_right hp.pos hba)
  rw [ha, hb, mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right hp.pos hab

/-- A group of order `p ^ b` has at least `p ^ (b * (b - 1))` ordered generating `b`-tuples. -/
theorem generatingTuples_card_lower (hp : p.Prime) (hG : Nat.card G = p ^ b) :
    p ^ (b * (b - 1)) ≤ Nat.card {f : Fin b → G // Subgroup.closure (Set.range f) = ⊤} := by
  apply generatingTuples_card_lower_of_growth hp.two_le hG.ge
  · rw [hG]
    exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self b)
  · exact subgroupGrowth_of_prime_power hp hG

end Erdos1162

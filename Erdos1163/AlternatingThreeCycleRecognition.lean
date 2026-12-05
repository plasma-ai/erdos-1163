module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Automorphisms of alternating groups preserve 3-cycles

In degree `n ≥ 7`, every automorphism of the alternating group on `Fin n` sends 3-cycles to 3-cycles
(`alternating_automorphism_isThreeCycle`). An element of order three has cycle type `k` copies of
`3`, and the 3-cycles have the largest centralizer among these; private factorial inequalities make
the comparison strict for `k ≥ 2`.
-/

public section

namespace Erdos1163

open Equiv Nat Subgroup

private theorem factorial_add_three (a : ℕ) :
    (a + 3)! = a ! * ((a + 1) * (a + 2) * (a + 3)) := by
  rw [show a + 3 = a + 2 + 1 by omega, factorial_succ,
    show a + 2 = a + 1 + 1 by omega, factorial_succ, factorial_succ]
  ring

private theorem triple_factorial_gt (k : ℕ) :
    3 ^ (k + 2) * (k + 3)! < (3 * (k + 2))! := by
  induction k with
  | zero => decide
  | succ k ih =>
    let a := 3 * (k + 2)
    have h₁ : 3 ≤ (a + 1) * (a + 2) := by
      have hm := Nat.mul_le_mul (show 1 ≤ a + 1 by omega) (show 3 ≤ a + 2 by
        dsimp only [a]
        omega)
      simpa only [one_mul] using hm
    have h₂ : k + 4 ≤ a + 3 := by dsimp only [a]; omega
    have hscale := Nat.mul_le_mul h₁ h₂
    have hpos : 0 < 3 * (k + 4) := by positivity
    change 3 ^ (k + 1 + 2) * (k + 1 + 3)! < (3 * (k + 1 + 2))!
    rw [show 3 * (k + 1 + 2) = a + 3 by dsimp only [a]; omega]
    calc
      3 ^ (k + 1 + 2) * (k + 1 + 3)! =
          (3 ^ (k + 2) * (k + 3)!) * (3 * (k + 4)) := by
        rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ,
          show k + 1 + 3 = k + 3 + 1 by omega, factorial_succ]
        ring
      _ < a ! * (3 * (k + 4)) := Nat.mul_lt_mul_of_pos_right ih hpos
      _ ≤ a ! * ((a + 1) * (a + 2) * (a + 3)) := Nat.mul_le_mul_left _ hscale
      _ = (a + 3)! := (factorial_add_three a).symm

private theorem order_three_centralizer_lt {n k : ℕ}
    (hn : 7 ≤ n) (hk : 2 ≤ k) (hnk : 3 * k ≤ n) :
    (n - 3 * k)! * 3 ^ k * k ! < (n - 3)! * 3 := by
  by_cases hk₂ : k = 2
  · subst k
    let a := n - 6
    have ha : n - 3 = a + 3 := by dsimp only [a]; omega
    have ha₁ : 2 ≤ a + 1 := by dsimp only [a]; omega
    have ha₂ : 3 ≤ a + 2 := by dsimp only [a]; omega
    have ha₃ : 4 ≤ a + 3 := by dsimp only [a]; omega
    have hm : 2 * 3 * 4 ≤ (a + 1) * (a + 2) * (a + 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul ha₁ ha₂) ha₃
    rw [ha, factorial_add_three]
    change a ! * 9 * 2 < a ! * ((a + 1) * (a + 2) * (a + 3)) * 3
    rw [mul_assoc (a !), mul_assoc (a !)]
    exact Nat.mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (by decide) (Nat.mul_le_mul_right 3 hm)) (factorial_pos _)
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  let a := n - 3 * (t + 3)
  let b := 3 * (t + 2)
  have hab : a + b = n - 3 := by dsimp only [a, b]; omega
  have hfac : a ! * b ! ≤ (n - 3)! := by
    rw [← hab]
    exact Nat.le_of_dvd (factorial_pos _) (factorial_mul_factorial_dvd_factorial_add _ _)
  calc
    _ = (a ! * (3 ^ (t + 2) * (t + 3)!)) * 3 := by
      change a ! * 3 ^ (t + 3) * (t + 3)! = _
      rw [show 3 ^ (t + 3) = 3 ^ (t + 2) * 3 from pow_succ 3 (t + 2)]
      ac_rfl
    _ < (a ! * b !) * 3 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (triple_factorial_gt t) (factorial_pos _)) (by decide)
    _ ≤ (n - 3)! * 3 := Nat.mul_le_mul_right _ hfac

private theorem centralizer_card_of_three_cycle_type {n k : ℕ} (hn : 7 ≤ n)
    (hk : 0 < k) (g : alternatingGroup (Fin n))
    (hg : (g : Perm (Fin n)).cycleType = Multiset.replicate k 3) :
    Nat.card (centralizer ({g} : Set (alternatingGroup (Fin n)))) * 2 =
      (n - 3 * k)! * 3 ^ k * k ! := by
  classical
  let A := alternatingGroup (Fin n)
  let D := centralizer ({(g : Perm (Fin n))} : Set (Perm (Fin n)))
  have hD : ¬ D ≤ A := by
    intro hle
    have h := (Perm.centralizer_le_alternating_iff.mp hle).2
    by_cases hk₁ : k = 1
    · have hsum := h.1
      rw [hg, hk₁] at hsum
      simp at hsum
      omega
    · have hcount := h.2 3
      rw [hg, Multiset.count_replicate_self] at hcount
      omega
  have hfin : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hi : A.relIndex D = 2 := by
    have hdvd := A.relIndex_dvd_index_of_normal (K := D)
    rw [show A.index = 2 from alternatingGroup.index_eq_two] at hdvd
    exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (mt relIndex_eq_one.mp hD)
  let e : centralizer ({g} : Set A) ≃ A.subgroupOf D :=
    { toFun := fun x => ⟨⟨x.val.val, by
        rw [mem_centralizer_singleton_iff]
        exact congrArg Subtype.val (mem_centralizer_singleton_iff.mp x.property)⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, by
        rw [mem_centralizer_singleton_iff]
        exact Subtype.ext (mem_centralizer_singleton_iff.mp x.val.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, ← hi, Subgroup.relIndex, Subgroup.card_mul_index]
  change Nat.card (centralizer ({(g : Perm (Fin n))} : Set (Perm (Fin n)))) = _
  rw [Perm.nat_card_centralizer, hg]
  simp [hk.ne', mul_comm k 3]

/-- An automorphism of the alternating group in degree at least seven preserves
the 3-cycles, which have largest centralizer among elements of order three. -/
theorem alternating_automorphism_isThreeCycle {n : ℕ} (hn : 7 ≤ n)
    (f : MulAut (alternatingGroup (Fin n))) (g : alternatingGroup (Fin n))
    (hg : (g : Perm (Fin n)).IsThreeCycle) : ((f g : alternatingGroup (Fin n)) : Perm (Fin n)).IsThreeCycle := by
  classical
  let A := alternatingGroup (Fin n)
  have ho : orderOf ((f g : A) : Perm (Fin n)) = 3 := by
    change orderOf (A.subtype (f g)) = 3
    rw [orderOf_injective A.subtype A.subtype_injective, f.orderOf_eq,
      ← orderOf_injective A.subtype A.subtype_injective]
    exact hg.orderOf
  obtain ⟨j, hj⟩ := Perm.cycleType_prime_order (ho ▸ Nat.prime_three)
  rw [ho] at hj
  have hdeg : 3 * (j + 1) ≤ n := by
    have hs := Finset.card_le_univ ((f g : A) : Perm (Fin n)).support
    rw [← Perm.sum_cycleType, hj] at hs
    simp only [Multiset.sum_replicate, Nat.nsmul_eq_mul, Fintype.card_fin] at hs
    omega
  have hcard : Nat.card (centralizer ({g} : Set A)) = Nat.card (centralizer ({f g} : Set A)) := by
    exact Nat.card_congr
      { toFun := fun x => ⟨f x.val, by
          rw [mem_centralizer_singleton_iff, ← map_mul, ← map_mul,
            mem_centralizer_singleton_iff.mp x.property]⟩
        invFun := fun x => ⟨f.symm x.val, by
          apply mem_centralizer_singleton_iff.mpr
          apply f.injective
          rw [map_mul, map_mul, f.apply_symm_apply, mem_centralizer_singleton_iff.mp x.property]⟩
        left_inv := fun x => Subtype.ext (f.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (f.apply_symm_apply x.val) }
  have hsingle : (g : Perm (Fin n)).cycleType = Multiset.replicate 1 3 := by
    simpa only [Multiset.replicate_one] using hg.cycleType
  have h₁ := centralizer_card_of_three_cycle_type hn (by decide) g hsingle
  have h₂ := centralizer_card_of_three_cycle_type hn (Nat.succ_pos j) (f g) hj
  rw [hcard, h₂] at h₁
  simp only [mul_one, pow_one, factorial_one] at h₁
  by_cases hj₀ : j = 0
  · subst j
    simpa only [Perm.IsThreeCycle, zero_add, Multiset.replicate_one] using hj
  · exact False.elim ((order_three_centralizer_lt hn (by omega) hdeg).ne h₁)

end Erdos1163

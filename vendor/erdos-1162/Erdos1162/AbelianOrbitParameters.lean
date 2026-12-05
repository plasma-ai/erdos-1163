module

public import Erdos1162.OrbitLabelCount
public import Erdos1162.AbelianOrbitCover
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Binary and odd parameters of an orbit product

For a labelling `f : Fin n → Fin n`, assume each fibre group `L i` has order at most the larger of
one and the fibre size. `exists_mixed_orbit_parameters` writes the product order as `2^a · u` with
`u` odd, `16a + badPointCount f ≤ 8n` and `u ≤ 3^(⌊(n-2a)/3⌋+1)`. The bad points are the points in
fibres of size other than two or four.
-/

public section

namespace Erdos1162.AbelianOrbit

private theorem mixed_orbit_bounds {m a u : ℕ} (hu : Odd u) (h : 2^a * u ≤ max 1 m) :
    (16*a + (if m=2 ∨ m=4 then 0 else m) ≤ 8*m) ∧ u^3 ≤ 3^(m - 2*a) := by
  have hup : 0 < u := Nat.pos_of_ne_zero (fun he => by simp [he] at hu)
  have ht : 2^a ≤ max 1 m := (Nat.le_mul_of_pos_right _ hup).trans h
  constructor
  · by_cases hm : m = 0
    · subst m
      have ha : a = 0 := by
        by_contra! hpos
        have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
        simp only [max_eq_left (by decide : 0 ≤ 1), pow_one] at *
        omega
      simp [ha]
    · apply binary_orbit_dimension_deficit
      rwa [max_eq_right (by omega : 1 ≤ m)] at ht
  · by_cases hu₁ : u = 1
    · subst u
      rw [one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    · have h₂ : 2 ≤ u := by omega
      have hm : 1 ≤ m := by
        have hh := Nat.le_mul_of_pos_left u (Nat.two_pow_pos a)
        omega
      rw [max_eq_right hm] at h
      have hh := (Nat.mul_le_mul_right u (Nat.lt_two_pow_self (n := a))).trans h
      have ha := Nat.mul_le_mul_left a h₂
      rw [Nat.succ_mul] at hh
      exact (cube_le_three_pow u).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Split the product of the orbit-image orders into a power of two and its
odd part. Orbits other than pairs and quartets reduce the binary exponent. -/
theorem exists_mixed_orbit_parameters {n : ℕ} (f : Fin n → Fin n)
    (L : ∀ i, Subgroup (Equiv.Perm (Fiber f i)))
    (hL : ∀ i, Nat.card (L i) ≤ max 1 (Nat.card (Fiber f i))) :
    ∃ a u : ℕ, Nat.card (∀ i, L i) = 2^a * u ∧ Odd u ∧
      16*a + badPointCount f ≤ 8*n ∧ u ≤ 3^((n-2*a)/3+1) := by
  classical
  let m (i : Fin n) := Nat.card (Fiber f i)
  choose a u ho he using fun i => Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := L i)).ne'
  have hl (i : Fin n) := mixed_orbit_bounds (m := m i) (a := a i) (u := u i) (ho i)
    ((he i).symm.trans_le (hL i))
  refine ⟨∑ i, a i, ∏ i, u i, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_pi]
    simp only [he, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  · exact Finset.prod_induction u Odd (fun _ _ hx hy => hx.mul hy) odd_one (fun i _ => ho i)
  · have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hl i).1)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, show ∑ i, m i = n from sum_fibers f] at ht
    exact ht
  · have hsum : (∑ i, (m i - 2*a i)) + 2 * (∑ i, a i) = n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hi (i : Fin n) : 2*a i ≤ m i := by have := (hl i).1; omega
      simpa only [Nat.sub_add_cancel (hi _)] using sum_fibers f
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.zero_le _)
    calc
      _ = ∏ i, u i ^ 3 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ i, 3^(m i - 2*a i) := Finset.prod_le_prod' (fun i _ => (hl i).2)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)

end Erdos1162.AbelianOrbit

module

public import Erdos1162.ConfigurationEmbedding
public import Erdos1162.ConfigurationLocalLimit
public import Mathlib.Tactic.Positivity

/-!
# Point masses of the configuration order law

For `r > 0`, `k ∈ ℕ` and a Boolean marker `s`, the probability that a uniform degree-`n`
configuration has order `2^k * 3^s.toNat` equals the probability of sector `s` times the probability
in its ideal order model that the exponent of two is `k` (`model_order_atom`). Orders outside the
two families `2^k` and `3 * 2^k` have mass zero (`model_order_atom_eq_zero`).
-/

@[expose] public section

open Erdos1162 MeasureTheory
open scoped NNReal

namespace Erdos1163

/-- The mass at `2^k * 3^s` is the probability of the marker `s` times the
conditional mass of the binary exponent `k`. -/
theorem model_order_atom {r : ℝ≥0} (hr : 0 < r) (n k : ℕ) (s : Bool) :
    uniformFraction (fun x : DegreeConfiguration n => configurationOrder x = 2 ^ k * 3 ^ s.toNat) =
      sectorProbability r (n / 2) (decide (n % 2 = 1)) s *
        (idealOrderMeasure r (n / 2) s.toNat).real
          {x | (idealOrder s.toNat x).factorization 2 = k} := by
  have htwo : (2 ^ k * 3 ^ s.toNat).factorization 2 = k := by
    simp [Nat.factorization_mul (by positivity : 2 ^ k ≠ 0) (by positivity : 3 ^ s.toNat ≠ 0),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  have hodd : oddOrderPart (2 ^ k * 3 ^ s.toNat) = 3 ^ s.toNat := by
    rw [oddOrderPart, htwo, Nat.mul_div_cancel_left _ (by positivity)]
  have hevent (x : DegreeConfiguration n) :
      configurationOrder x = 2 ^ k * 3 ^ s.toNat ↔
        oddOrderPart (configurationOrder x) = 3 ^ s.toNat ∧
          ((configurationOrder x).factorization 2 : ℤ) = k := by
    constructor
    · intro hx
      rw [hx, hodd, htwo]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hodd, htwo⟩
      have hk : (configurationOrder x).factorization 2 = k := by exact_mod_cast htwo
      rw [← hodd, ← hk, oddOrderPart, Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
  simp_rw [hevent]
  simpa only [idealOrder_factorization_two, ← Int.natCast_add, Int.ofNat_inj] using
    configuration_exponent_joint hr (n / 2) (decide (n % 2 = 1)) s (k : ℤ)

/-- Every configuration order is a power of two or three times a power of two. -/
theorem model_order_atom_eq_zero (n m : ℕ)
    (hm : ¬ ∃ (k : ℕ) (s : Bool), m = 2 ^ k * 3 ^ s.toNat) :
    uniformFraction (fun x : DegreeConfiguration n => configurationOrder x = m) = 0 := by
  have hevent (x : DegreeConfiguration n) : ¬configurationOrder x = m := by
    intro hx
    apply hm
    rw [← hx, configurationOrder, idealOrder]
    exact ⟨_, _, rfl⟩
  simp [hevent, uniformFraction]

end Erdos1163

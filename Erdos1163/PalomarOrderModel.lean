module

public import Erdos1163.OrderDistribution
import Erdos1162.LabelledProfiles
import Mathlib.Tactic.NormNum

/-!
# Explicit profile formula for the configuration order law

Defines `orderModelProbability n orders` as a weighted average over orbit profiles (the numbers of
dihedral, Klein, two-point and eight-point orbits, and a marker for the three-point orbit) of the
proportion of subspaces of `(ZMod 2) ^ (n / 2)` whose resulting order lies in `orders`. It equals
the probability of the order event for a uniform labelled configuration
(`orderModelProbability_eq_configuration`).
-/

@[expose] public section

open Erdos1162
open scoped NNReal

namespace Erdos1163

/-- The configuration probability of an order event. The profile coordinates
are the numbers of dihedral, Klein, two-point, and eight-point orbits, followed
by the Boolean marker for the three-point orbit. Given a profile, the binary
subspace is uniform. -/
noncomputable def orderModelProbability (n : ℕ) (orders : Set ℕ) : ℝ :=
  let R := n / 2
  let box := Finset.range (R + 1)
  let profiles := ((((box ×ˢ box) ×ˢ box) ×ˢ box) ×ˢ (Finset.univ : Finset Bool)).filter
    (fun p => (p.2 = true → n % 2 = 1) ∧
      p.1.1.2 + 2 * (p.1.1.1.1 + p.1.1.1.2) + p.2.toNat + 4 * p.1.2 = R)
  let w (d k : ℕ) : ℝ := (1 / (d : ℝ)) ^ k / k.factorial
  let weight (p : (((ℕ × ℕ) × ℕ) × ℕ) × Bool) : ℝ :=
    w 8 p.1.1.1.1 * w 24 p.1.1.1.2 * w 2 p.1.1.2 * w 384 p.1.2 * (1 / 6) ^ p.2.toNat
  letI : AddCommGroup (ZMod 2) := Ring.toAddCommGroup
  let U := Submodule (ZMod 2) (Fin R → ZMod 2)
  (∑ p ∈ profiles, weight p *
    ((Nat.card {u : U // 2 ^ (Module.finrank (ZMod 2) u + p.1.1.1.1 + p.1.2) *
      3 ^ p.2.toNat ∈ orders} : ℝ) / Nat.card U)) /
    (∑ p ∈ profiles, weight p)

/-- The explicit profile formula gives the event probability of a uniform labelled configuration. -/
theorem orderModelProbability_eq_configuration (n : ℕ) (orders : Set ℕ) :
    orderModelProbability n orders =
      uniformFraction (fun x : DegreeConfiguration n => configurationOrder x ∈ orders) := by
  classical
  let R := n / 2
  let ε : Bool := decide (n % 2 = 1)
  let U := Submodule (ZMod 2) (Fin R → ZMod 2)
  let P (p : OrbitProfile) (u : U) : Prop :=
    2 ^ (Module.finrank (ZMod 2) u + p.1.1.1.1 + p.1.2) * 3 ^ p.2.toNat ∈ orders
  have h := labelledConfiguration_probability (1 : ℝ≥0) (by norm_num) ε R P
  rw [profile_conditional_expectation _ (by norm_num : (0 : ℝ≥0) < 1)] at h
  let box := Finset.range (R + 1)
  have hf : ((((box ×ˢ box) ×ˢ box) ×ˢ box) ×ˢ (Finset.univ : Finset Bool)).filter
      (fun p => (p.2 = true → n % 2 = 1) ∧
        p.1.1.2 + 2 * (p.1.1.1.1 + p.1.1.1.2) + p.2.toNat + 4 * p.1.2 = R) =
      profileFiber R ε := by
    ext ⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
      mem_profileFiber, profileRank, lightDegree, box, ε, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hparity, hrank⟩
      exact ⟨hparity, hrank⟩
    · rintro ⟨hparity, hrank⟩
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hparity, hrank⟩
  unfold orderModelProbability
  dsimp only
  rw [hf]
  exact h.symm

end Erdos1163

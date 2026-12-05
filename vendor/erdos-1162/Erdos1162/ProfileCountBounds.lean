module

public import Erdos1162.CountingFormula

/-!
# Profile contributions and an octet lower bound

`profileContribution_le_configurationCount` shows that each admissible profile `p` of rank `R`
contributes `(2R+ε)! · profileWeight p` times the number of subspaces of `F₂^R` to the number of
labelled configurations. Using the profile with as many eight-point blocks as possible,
`octetProfile_benchmark_lower` bounds `n!` times the number of subspaces of `F₂^R`, where
`R = ⌊n/2⌋`, by `384^⌊R/4⌋ ⌊R/4⌋! · 2^(R mod 4) (R mod 4)!` times `subgroupCountBenchmark n`.
-/

@[expose] public section

namespace Erdos1162

/-- Every admissible profile contributes its layout count times the number of binary subspaces. -/
theorem profileContribution_le_configurationCount {R : ℕ} {ε : Bool} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) :
    ((2*R + ε.toNat).factorial : ℝ) * profileWeight p *
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) ≤ Nat.card (LabelledConfiguration R ε) := by
  let U := Submodule (ZMod 2) (Fin R → ZMod 2)
  let f : ProfileLayout ε p × U → LabelledConfiguration R ε := fun x => ⟨⟨p, hp⟩, x⟩
  have hi : Function.Injective f := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at h
  rw [← card_profileLayout hp]
  exact_mod_cast h

/-- The profile with as many eight-point blocks as possible gives an explicit lower bound
that retains the factorial gain from labelling the points. -/
theorem octetProfile_benchmark_lower (n : ℕ) :
    (n.factorial : ℝ) * Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) ≤
      ((384 : ℝ) ^ (n/2/4) * (n/2/4).factorial * 2 ^ (n/2%4) * (n/2%4).factorial) *
        subgroupCountBenchmark n := by
  let R := n / 2
  let ε := decide (n % 2 = 1)
  let p : OrbitProfile := ((((0, 0), R % 4), R / 4), false)
  have hp : p ∈ profileFiber R ε := by
    simp [p, profileRank, lightDegree]
    omega
  have h := profileContribution_le_configurationCount hp
  rw [degree_from_rank_parity n, card_configuration_eq_benchmark] at h
  let D : ℝ := 384 ^ (R/4) * (R/4).factorial * 2 ^ (R%4) * (R%4).factorial
  have hw : D * profileWeight p = 1 := by
    simp [D, p, profileWeight, orbitWeight]
    field_simp
  change _ ≤ D * subgroupCountBenchmark n
  calc
    _ = D * ((n.factorial : ℝ) * profileWeight p *
        Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))) := by
      calc
        _ = (D * profileWeight p) * ((n.factorial : ℝ) *
              Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))) := by rw [hw, one_mul]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by dsimp [D]; positivity)

end Erdos1162

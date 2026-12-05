module

public import Erdos1162.ConfigurationJointProjection
public import Erdos1162.RealizedRemainder

/-!
# Realized configurations without joint block projections

`jointProjectionDeficientRealizedRatio_le` bounds the benchmark-normalized count of subgroups of
`S_n` realized from configurations that fail to project fully onto some set of at most `w` blocks by
`10 · 2^(4w) (w + 1)(n + 1)^w 2^(-n/8)`, the bound for those configurations themselves.
-/

@[expose] public section

namespace Erdos1162

/-- The image of configurations missing a bounded block projection has at
most the same benchmark-normalized count as the configurations themselves. -/
theorem jointProjectionDeficientRealizedRatio_le (n w : ℕ) :
    subgroupFamilyRatio n (fun H => ∃ x : DegreeConfiguration n,
      ¬ ConfigurationJointFull w x ∧ configurationRealization n x = H) ≤
      10*(2:ℝ)^(4*w)*(w+1)*((n:ℝ)+1)^w*(2:ℝ)^(-(n:ℝ)/8) := by
  let A := {x : DegreeConfiguration n // ¬ ConfigurationJointFull w x}
  let B := {H : Subgroup (Equiv.Perm (Fin n)) // ∃ x : DegreeConfiguration n,
    ¬ ConfigurationJointFull w x ∧ configurationRealization n x = H}
  let f (x : A) : B := ⟨configurationRealization n x.val,x.val,x.property,rfl⟩
  have hf : Function.Surjective f := by
    intro H
    obtain ⟨x,hx,hH⟩ := H.property
    exact ⟨⟨x,hx⟩,Subtype.ext hH⟩
  have hc : (Nat.card B:ℝ) ≤ Nat.card A := by
    exact_mod_cast Nat.card_le_card_of_surjective f hf
  rw [subgroupFamilyRatio,← card_configuration_eq_benchmark]
  apply (div_le_div_of_nonneg_right hc (by positivity)).trans
  exact configurationJointFull_failure_le_degree n w (decide (n % 2 = 1))

end Erdos1162

/-- info: 'Erdos1162.jointProjectionDeficientRealizedRatio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.jointProjectionDeficientRealizedRatio_le

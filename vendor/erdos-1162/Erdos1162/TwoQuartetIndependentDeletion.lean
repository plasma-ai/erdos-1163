module

public import Erdos1162.EightAdditiveDeletion
public import Erdos1162.TwoQuartetKleinComparison

/-!
# Forward row for two quartets with a minimal Klein layer

`HasMinimalKleinTwoQuartetLocalAction` describes a transitive eight-point action with two minimal
blocks of four points whose translation kernel realizes both Klein factors independently, is minimal
normal and contains its centralizer. For some `K ≥ 0` and all sufficiently large `n` of either
parity, `minimal_klein_two_quartet_forward_row` bounds the family ratio of subgroups of `S_n` with
such a marked orbit (`HasMinimalKleinTwoQuartetOrbit`) by `K 2^(-n/256) / n` times the sum of the
total ratios below `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- The actual two-quartet action has the full binary Klein layer, which
is a minimal normal subgroup and contains its own centralizer. -/
def HasMinimalKleinTwoQuartetLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ ht : IsPretransitive U (Fin 8), letI := ht
    ∃ (x : Fin 8) (B : Set (Fin 8)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4),
      Nat.card (blockSystem U B) = 2 ∧ Function.Surjective (quartetTranslationCoordinates U hB hsize) ∧
        let E := quartetTranslationKernel U hB hsize
        (∀ N : Subgroup U, N.Normal → N ≤ E → N = ⊥ ∨ N = E) ∧
          Subgroup.centralizer (E : Set U) ≤ E

/-- A marked eight-point orbit with the full minimal Klein layer in the
actual two-quartet chart. -/
def HasMinimalKleinTwoQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, HasMinimalKleinTwoQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

/-- The full minimal Klein two-quartet branch has the same exponential
earlier-degree bound in both ambient parities. -/
theorem minimal_klein_two_quartet_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasMinimalKleinTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply eight_point_additive_recurrence HasMinimalKleinTwoQuartetLocalAction
  intro U hU
  obtain ⟨ht,x,B,hB,hsize,hblocks,hfull,hmin,hself⟩ := hU
  let := ht
  obtain ⟨V,hV⟩ := two_quartet_independent_quotient_maps_le U hB hsize hblocks hfull hmin hself
  let A := Nat.card (U ≃* U)
  refine ⟨V,A,1,Nat.cast_nonneg A,zero_le_one,fun b J => ?_⟩
  have hpow : (2:ℝ)^(b/2:ℕ) ≤ (2:ℝ)^((1/2:ℝ)*b) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (2:ℝ)*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.mul_div_le b 2
    linarith
  calc
    _ ≤ (A:ℝ)*(2:ℝ)^(b/2:ℕ)+(Nat.card (OrbitQuotientMap J V):ℝ) := by
      exact_mod_cast hV b J
    _ ≤ _ := by
      rw [one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg A)) le_rfl

/-- info: 'Erdos1162.minimal_klein_two_quartet_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimal_klein_two_quartet_forward_row

end Erdos1162

module

public import Erdos1162.NineSignlessComparison
public import Erdos1162.NineSignlessMarkedComparison
public import Erdos1162.EvenRemainderAssembly

/-!
# Forward rows for signless nine-point orbits

Defines `NineSignlessLocalAction` (a transitive `U ≤ S₉` with a three-point minimal block whose
signed quotient acts faithfully on the three blocks) and `HasNineSignlessOrbit`.
`nine_signless_orbit_forward_row` shows that subgroups with such an orbit have family ratio
eventually at most `K·2^(-n/256)/n` times the sum of all subgroup ratios in smaller degrees, and
`nine_signless_orbit_even_polynomial` deduces every inverse polynomial forward bound in even degree.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

/-- A literal transitive nine-point action with an original triple block
whose signed quotient acts faithfully on the three original blocks. -/
def NineSignlessLocalAction (U : Subgroup (Perm (Fin 9))) : Prop :=
  ∃ htrans : IsPretransitive U (Fin 9),
    letI := htrans
    ∃ (x : Fin 9) (B : Set (Fin 9)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3),
      (wreathTopHom (tripleBlockSignWreath U hB hsize)).ker = ⊥

/-- The ambient subgroup induces a literal action of the specified kind on
an ordered support of size nine. -/
def HasNineSignlessOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, NineSignlessLocalAction U ∧ ∃ u, InducesLocalAction H u U

/-- Signless imprimitive nine-point orbits satisfy the exponential forward
row with the comparator on the original three blocks. -/
theorem nine_signless_orbit_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasNineSignlessOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply nine_signless_quotient_comparison_family_forward_row NineSignlessLocalAction
  intro U hU
  obtain ⟨htrans,x,B,hB,hsize,hsign⟩ := hU
  let := htrans
  exact nine_signless_quotient_maps_le U hB hsize hsign

/-- The same actual orbit family satisfies every polynomial forward bound
in even ambient degree. -/
theorem nine_signless_orbit_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNineSignlessOrbit H) := by
  obtain ⟨K,hK,h⟩ := nine_signless_orbit_forward_row
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)

/-- info: 'Erdos1162.nine_signless_orbit_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_signless_orbit_even_polynomial

end Erdos1162

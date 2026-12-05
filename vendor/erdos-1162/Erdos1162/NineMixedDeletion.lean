module

public import Erdos1162.NineMixedComparison
public import Erdos1162.NineMixedMarkedComparison
public import Erdos1162.EvenRemainderAssembly

/-!
# Forward rows for mixed-sign nine-point orbits

Defines `NineMixedLocalAction` (a transitive `U ≤ S₉` with a three-point minimal block whose signed
block kernel has mixed signs) and `HasNineMixedOrbit`. `nine_mixed_orbit_forward_row` shows that
subgroups with such an orbit have family ratio eventually at most `K·2^(-n/256)/n` times the sum of
all subgroup ratios in smaller degrees, and `nine_mixed_orbit_even_polynomial` deduces every inverse
polynomial forward bound in even degree.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- A transitive nine-point action with an original triple block whose
signed block kernel has mixed signs. -/
def NineMixedLocalAction (U : Subgroup (Perm (Fin 9))) : Prop :=
  ∃ htrans : IsPretransitive U (Fin 9),
    letI := htrans
    ∃ (x : Fin 9) (B : Set (Fin 9)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3),
      HasMixedTernarySigns (tripleBlockSignWreath U hB hsize)

/-- The subgroup induces the specified mixed-sign local action on an ordered
support of size nine. -/
def HasNineMixedOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, NineMixedLocalAction U ∧ ∃ u, InducesLocalAction H u U

/-- The actual mixed-sign orbit family satisfies the exponential forward
row using the unmarked exterior and its faithful signed comparison. -/
theorem nine_mixed_orbit_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasNineMixedOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply nine_additive_quotient_comparison_family_forward_row NineMixedLocalAction
  intro U hU
  obtain ⟨htrans,x,B,hB,hsize,hmix⟩ := hU
  let := htrans
  obtain ⟨V,hV⟩ := nine_mixed_quotient_maps_le U hB hsize hmix
  exact ⟨V,Nat.card (U ≃* U),hV⟩

/-- The actual mixed-sign orbit family satisfies every polynomial forward
bound in even ambient degree. -/
theorem nine_mixed_orbit_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNineMixedOrbit H) := by
  obtain ⟨K,hK,h⟩ := nine_mixed_orbit_forward_row
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)

/-- info: 'Erdos1162.nine_mixed_orbit_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_mixed_orbit_even_polynomial

end Erdos1162

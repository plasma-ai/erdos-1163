module

public import Erdos1162.MinimalBlock
public import Erdos1162.IndexChain

/-!
# Minimal blocks of size p for transitive p-groups

`exists_prime_original_minimal_block` shows that a finite transitive `p`-group action of degree
greater than `p` has, through each point `x`, a minimal nontrivial block of size exactly `p`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open MulAction

/-- In a finite transitive `p`-group action of degree greater than `p`,
the original point stabilizer has a proper cover with an actual fibre of size `p`. -/
theorem exists_prime_original_minimal_block
    {p : ℕ} [Fact p.Prime] {A X : Type} [Group A] [Finite A] [Finite X]
    [MulAction A X] [IsPretransitive A X] (hp : IsPGroup p A)
    (x : X) (hdegree : p < Nat.card X) :
    ∃ B : Set X, IsMinimalBlock A x B ∧ Nat.card B = p := by
  classical
  let S := stabilizer A x
  have hindex : S.index = Nat.card X := index_stabilizer_of_transitive A x
  have hS : S < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    rw [he, Subgroup.index_top] at hindex
    have hp := (Fact.out : p.Prime).two_le
    omega
  let : Finite (Subgroup A) :=
    Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  let : Fintype (Subgroup A) := Fintype.ofFinite _
  let : LocallyFiniteOrder (Subgroup A) := Fintype.toLocallyFiniteOrder
  obtain ⟨K, hSK, _⟩ := exists_covBy_le_of_lt hS
  have hKindex : S.relIndex K = p := Erdos1162.IsPGroup.relIndex_eq_of_covBy hp hSK
  have hK : K < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    rw [he, Subgroup.relIndex_top_right, hindex] at hKindex
    exact (ne_of_gt hdegree) hKindex
  refine ⟨orbit K x, isMinimalBlock_orbit hSK hK.ne, ?_⟩
  exact (card_orbit_eq_relIndex K x).trans hKindex

/-- info: 'Erdos1162.exists_prime_original_minimal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_prime_original_minimal_block

end Erdos1162

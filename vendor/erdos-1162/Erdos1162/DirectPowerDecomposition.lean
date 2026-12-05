module

public import Erdos1162.CenterlessSimpleProduct

/-! Direct power decompositions of a group.

A direct power decomposition of a group `E` consists of a positive natural number `n`, a finite
simple centreless group `T` and an isomorphism from `E` onto the product `T^n` of copies of `T`
indexed by `Fin n`. A subgroup is trivial or a power of a simple group when it is trivial or,
as a group in its own right, has a direct power decomposition. -/

@[expose] public section

universe u

namespace Erdos1162

/-- A direct power decomposition `(n, T, θ)` of a group `E`: a natural number `n ≥ 1`, a finite
simple centreless group `T` in the universe of `E`, and an isomorphism `θ` from `E` onto the
product `T^n` of copies of `T` indexed by `Fin n`. -/
structure DirectPowerDecomposition (E : Type u) [Group E] where
  /-- The number `n` of factors. -/
  n : ℕ
  /-- The number of factors is positive. -/
  n_pos : 0 < n
  /-- The simple factor `T`. -/
  T : Type u
  /-- The group structure of the factor `T`. -/
  [group : Group T]
  /-- The factor `T` is finite. -/
  [finite : Finite T]
  /-- The factor `T` is simple. -/
  [isSimpleGroup : IsSimpleGroup T]
  /-- The factor `T` is centreless. -/
  [isCenterless : IsCenterless T]
  /-- The isomorphism `θ` from `E` onto `T^n`. -/
  equiv : E ≃* (Fin n → T)

attribute [instance] DirectPowerDecomposition.group DirectPowerDecomposition.finite
  DirectPowerDecomposition.isSimpleGroup DirectPowerDecomposition.isCenterless

/-- A subgroup `N` of a group `Q` is trivial or a power of a simple group when `N` is trivial or,
as a group in its own right, has a direct power decomposition. -/
def IsTrivialOrPowerOfSimple {Q : Type u} [Group Q] (N : Subgroup Q) : Prop :=
  N = ⊥ ∨ Nonempty (DirectPowerDecomposition N)

end Erdos1162

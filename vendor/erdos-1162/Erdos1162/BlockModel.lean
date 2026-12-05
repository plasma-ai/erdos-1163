module

public import Erdos1162.OrbitNormalizers
public import Mathlib.Algebra.Field.ZMod

/-!
# Binary orbit blocks of the six orbit types

Records the binary quotient dimensions `profileOrbitRank` and the quotient kernel orders
`profileOrbitKernelCard` of the six orbit types, in profile order. Defines
`BinaryOrbitBlock d k c N`: a transitive permutation group of degree `d` with a surjection onto
`(ℤ/2)^k` whose kernel has order `c`, and with normalizer `N`.
-/

@[expose] public section

namespace Erdos1162

/-- The binary quotient dimensions of the six orbit types, in profile order. -/
def profileOrbitRank : Fin 6 → ℕ := ![2, 2, 1, 4, 1, 0]

/-- The quotient kernel orders of the six orbit types, in profile order. -/
def profileOrbitKernelCard : Fin 6 → ℕ := ![2, 1, 1, 2, 3, 1]

/-- A transitive permutation block with its binary quotient and relabelling group. -/
structure BinaryOrbitBlock (d k c : ℕ) (N : Subgroup (Equiv.Perm (Fin d))) where
  group : Subgroup (Equiv.Perm (Fin d))
  quotient : group →* Multiplicative (Fin k → ZMod 2)
  quotient_surjective : Function.Surjective quotient
  card_ker : Nat.card quotient.ker = c
  transitive : ∀ x y : Fin d, ∃ g : group, g.1 x = y
  normalizer_eq : Subgroup.normalizer (group : Set _) = N

end Erdos1162

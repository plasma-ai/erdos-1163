module

public import Erdos1162.BoundedElementaryCompressionCapacities
public import Erdos1162.BoundedWreathNormalGeneration
public import Erdos1162.InducedUniformCapacity

/-!
# Normal generation and rank increments of commutative wreath layers

For fixed `B`, every `ε > 0` and all sufficiently large `s`, consider an embedding into `D ≀ Q` with
`|D| ≤ B`, transitive top `Q` of degree `s`, surjectivity onto `Q` and surjectivity on block
stabilizers. At each commutative minimal normal subgroup of `D`,
`bounded_commutative_wreath_normal_generation` bounds the normal generation number of the
compression kernel by `εs`. `bounded_commutative_wreath_rank_increment` bounds the rank of the
embedded group by the rank of its compressed image plus `εs`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MulAction
open scoped IsMulCommutative

namespace Erdos1162

/-- Bounded commutative compression kernels have sublinear normal generation. -/
theorem bounded_commutative_wreath_normal_generation :
    BoundedCommutativeWreathNormalGeneration := by
  intro B ε hε
  filter_upwards [bounded_commutative_compression_capacities_of_induced
    induced_uniform_eventually_small B ε hε] with s hs
  intro A D _ _ _ _ Q ht hD ρ hρ hTop _ N _ hN hMin hComm
  obtain ⟨_,_,_,_,_,_,hRank,_⟩ := hs Q ht hD ρ hρ hTop N hN hMin hComm
  exact hRank

/-- The rank gained along a bounded commutative wreath layer is sublinear
in the number of blocks. -/
theorem bounded_commutative_wreath_rank_increment :
    BoundedCommutativeWreathRankIncrement :=
  bounded_commutative_wreath_rank_increment_of_normal_generation
    bounded_commutative_wreath_normal_generation

/-- info: 'Erdos1162.bounded_commutative_wreath_rank_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_commutative_wreath_rank_increment

end Erdos1162

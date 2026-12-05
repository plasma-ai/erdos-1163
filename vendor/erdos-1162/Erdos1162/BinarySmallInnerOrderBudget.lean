module

public import Erdos1162.BinarySmallInnerDimension
public import Erdos1162.NormalGenerationGapAbelianization

/-!
# Rank-nine order budget over a small inner top

For a rank-nine 2-group `U`, take cyclic coordinates on pairs and a second system of cyclic
coordinates for the block group on eight pairs. If the inner top is transitive of order at most
sixteen and the outer block kernel requires at least four normal generators,
`rank_nine_small_inner_order_budget` bounds both the order of the outer block group and the order of
the derived subgroup of `U` by `1024`.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
  [IsPretransitive E.blockPerm.range (Fin 8)]

/-- The actual small inner top case gives the two order bounds required
for the rank-nine quotient budget. -/
theorem rank_nine_small_inner_order_budget (hU : IsPGroup 2 U)
    (hrank : Group.rank U = 9) (hwide : 4 ≤ normalGenerationNumber F.blockKernel)
    (hsmall : Nat.card E.blockPerm.range ≤ 16) :
    Nat.card F.blockPerm.range ≤ 1024 ∧ Nat.card (commutator U) ≤ 1024 := by
  obtain ⟨htop,hsource⟩ := F.small_inner_wide_orders E hU hwide hsmall
  let : Finite (Abelianization U) := Finite.of_surjective Abelianization.of
    (QuotientGroup.mk'_surjective (commutator U))
  have hAb := (powMonoidHom (α := Abelianization U) 2).ker.card_le_card_group
  rw [BinaryNormalF.card_abelianization_sq_ker hU,hrank] at hAb
  have hcard := (commutator U).card_mul_index
  change Nat.card (commutator U) * Nat.card (Abelianization U) = Nat.card U at hcard
  have hbound : Nat.card (commutator U) * 2^9 ≤ 1024 * 2^9 := calc
    _ ≤ Nat.card (commutator U) * Nat.card (Abelianization U) :=
      Nat.mul_le_mul_left _ hAb
    _ = Nat.card U := hcard
    _ ≤ _ := hsource
  exact ⟨htop,Nat.le_of_mul_le_mul_right hbound (by decide +kernel)⟩

end Erdos1162.CyclicBlockCoordinates

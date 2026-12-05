module

public import Erdos1162.NineMixedTranslation
public import Erdos1162.NineMixedComparator
public import Erdos1162.MinimalDerivedHead
public import Erdos1162.NaturalFourQuotientCount
import Erdos1162.ComparedOrbitDeletion

/-!
# Quotient map comparison for mixed-sign nine-point actions

For a transitive `U ≤ S₉` with a three-point minimal block and mixed ternary signs
(`HasMixedTernarySigns`), `nine_mixed_quotient_maps_le` finds `V ≤ S₆` such that the quotient maps
from any `J ≤ S_b` to `U` number at most those to `V` plus `|Aut(U)|·3^(b/3)`. The extra term pays
one ternary exterior character for full epimorphisms, and all other quotient axes are counted in the
faithful signed action on six labels.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- The mixed-sign imprimitive nine-point action pays one ternary exterior
character for full epimorphisms. All other quotient axes are counted in its
faithful signed action on six labels. -/
theorem nine_mixed_quotient_maps_le (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
    {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)
    (hmix : HasMixedTernarySigns (tripleBlockSignWreath U hB hsize)) :
    ∃ V : Subgroup (Perm (Fin 6)), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ Nat.card (OrbitQuotientMap J V) +
        Nat.card (U ≃* U)*3^(b/3) := by
  let : Group.IsSolvable U := nine_triple_block_isSolvable U hB hsize
  let E := nineTripleTranslationKernel U hB hsize
  let f := nineTripleSignPermutation U hB hsize
  let π := QuotientGroup.mk' E
  have hE := nine_triple_translation_kernel_ne_bot U hB hsize
  have hmin := nine_mixed_translation_minimal U hB hsize hmix
  have hself := nine_mixed_translation_self_centralizing U hB hsize hmix
  obtain ⟨χ,hχ⟩ := nine_translation_exists_ternary_character U hB hsize
  refine ⟨f.range,fun b J => ?_⟩
  have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
    change (QuotientGroup.mk' E).ker ≤ N
    rw [QuotientGroup.ker_mk']
    exact minimal_self_centralizing_le_nontrivial_normal E hmin hself N hN hne
  have h := card_orbitQuotientMap_le_of_ker_le J π (QuotientGroup.mk'_surjective E) hker
  have hepi := solvable_minimal_self_centralizing_epimorphisms_le_prime_characters E
    hE hmin hself Nat.prime_three J χ hχ
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective (nineTripleSignPermutation_injective U hB hsize))] at h
  exact h.trans (Nat.add_le_add_left hepi _)

/-- info: 'Erdos1162.nine_mixed_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_mixed_quotient_maps_le

end Erdos1162

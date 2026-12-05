module

public import Erdos1162.OrbitNormalizers
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index

/-!
# The dihedral block of degree four

`dihedralBlock` is the centralizer of `squareFlip` in `S₄`. It preserves the partition into the two
pairs within which `squareFlip` interchanges the points, acts transitively
(`dihedralBlock_transitive`), and is self-normalizing (`dihedralBlock_normalizer`). The surjection
`dihedralBlockQuotient` onto `(ℤ/2)²` records the permutation of the pairs and the total flip
parity, with kernel of order two (`dihedralBlockQuotient_card_ker`).
-/

@[expose] public section

namespace Erdos1162

/-- The dihedral action preserving the two pairs interchanged by the central flip. -/
def dihedralBlock : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.centralizer {squareFlip}

private instance (g : Equiv.Perm (Fin 4)) : Decidable (g ∈ dihedralBlock) :=
  decidable_of_iff' _ Subgroup.mem_centralizer_singleton_iff

private instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

private instance : Fintype dihedralBlock :=
  inferInstanceAs (Fintype {g : Equiv.Perm (Fin 4) // g ∈ dihedralBlock})

def dihedralPairBits (g : Equiv.Perm (Fin 4)) : Multiplicative (Fin 2 → ZMod 2) :=
  Multiplicative.ofAdd ![((g 0).val / 2 : ℕ), (g 0).val + (g 2).val]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem dihedralPairBits_mul : ∀ g h : dihedralBlock,
    dihedralPairBits (g.1 * h.1) = dihedralPairBits g.1 * dihedralPairBits h.1 := by
  decide +kernel

/-- The square quotient records the swap of pairs and the total flip parity. -/
def dihedralBlockQuotient : dihedralBlock →* Multiplicative (Fin 2 → ZMod 2) where
  toFun g := dihedralPairBits g.1
  map_one' := by decide +kernel
  map_mul' := dihedralPairBits_mul

set_option maxRecDepth 4000 in
theorem dihedralBlockQuotient_surjective : Function.Surjective dihedralBlockQuotient := by
  change ∀ x : Fin 2 → ZMod 2, ∃ g : dihedralBlock, dihedralPairBits g.1 = Multiplicative.ofAdd x
  decide +kernel

set_option maxRecDepth 4000 in
theorem dihedralBlock_transitive : ∀ x y : Fin 4, ∃ g : dihedralBlock, g.1 x = y := by
  decide +kernel

theorem dihedralBlockQuotient_card_ker : Nat.card dihedralBlockQuotient.ker = 2 := by
  have h := dihedralBlockQuotient.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr dihedralBlockQuotient_surjective] at h
  have hcard := card_profileOrbitNormalizer (0 : Fin 6)
  change Nat.card dihedralBlock = 8 at hcard
  rw [hcard] at h
  have ht : Nat.card (⊤ : Subgroup (Multiplicative (Fin 2 → ZMod 2))) = 4 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv]
    change Nat.card (Fin 2 → ZMod 2) = 4
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [ht] at h
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem dihedralBlock_normalizer : Subgroup.normalizer (dihedralBlock : Set _) = dihedralBlock := by
  ext g
  rw [Subgroup.mem_normalizer_iff]
  revert g
  change ∀ g : Equiv.Perm (Fin 4), (∀ h : Equiv.Perm (Fin 4), h ∈ dihedralBlock ↔
    g * h * g⁻¹ ∈ dihedralBlock) ↔ g ∈ dihedralBlock
  decide +kernel

end Erdos1162

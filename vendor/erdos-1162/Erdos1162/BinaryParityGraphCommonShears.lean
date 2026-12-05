module

public import Erdos1162.BinaryCommonInnerFrame
public import Erdos1162.RegularPairConfiguration
public import Erdos1162.ExtraspecialPairConfiguration
public import Erdos1162.BinaryParityGraphRecovery

/-!
# Common shears in the regular and extraspecial parity graphs

Defines the values and pair sums of a common monomial in the pair numbering (`commonShearRow`). For
the regular and the extraspecial parity graphs, every form mask gives a graph matrix equal to a
configuration column inclusion (`Regular.matrix_eq`, `Extraspecial.matrix_eq`), and every common
shear row lies in the range of the zero-form column inclusion, with explicit preimages given by
`cCoords` (`Regular.zero_shear_mem`, `Extraspecial.zero_shear_mem`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable section

namespace Erdos1162.BinaryParityGraphCommonShears

open AlgebraicNormalForm (monomialFunction digitSet commonShearFamily)

/-- The values and pair sums of a common monomial in the pair numbering. -/
def commonShearRow (b : Fin 16) : Fin 16 → ZMod 2 :=
  Fin.append (fun j : Fin 8 => monomialFunction (digitSet b) (binaryCommonCoordinate (j, 0)))
    (fun j : Fin 8 => monomialFunction (digitSet b) (binaryCommonCoordinate (j, 0)) +
      monomialFunction (digitSet b) (binaryCommonCoordinate (j, 1)))

namespace Regular

/-- The sum basis of the regular parity graph is the constant vector. -/
def sumBasis : Fin 1 → Fin 8 → ZMod 2 := RegularPairConfiguration.pairSumBasis

theorem exists_form_mask : ∀ phi : Fin 1 → ZMod 2,
    ∃ p : Fin 2, digitVector 1 p.val = phi := by decide +kernel

theorem columns_eq : ∀ (p : Fin 2) (j : Fin 8),
    BinaryParityGraph.columns sumBasis (digitVector 1 p.val) j = digitVector 16 (RegularPairConfiguration.columnCode p j) := by
  decide +kernel

theorem matrix_eq (p : Fin 2) :
    BinaryParityGraph.matrix sumBasis (digitVector 1 p.val) = RegularPairConfiguration.columnInclusion p := by
  apply BinaryParityGraph.matrix_eq_of_columns
  intro j
  simpa only [RegularPairConfiguration.columnInclusion, linearMapOfCodes_single] using (columns_eq p j).symm

/-- This coordinate map gives explicit preimages of the common shears. -/
def cCoords : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  linearMapOfCodes 8 ![0, 128, 64, 32, 16, 8, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1]

theorem zero_shear_eq : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
    RegularPairConfiguration.columnInclusion 0 (cCoords (commonShearRow b)) = commonShearRow b := by
  decide +kernel

theorem zero_shear_mem (b : Fin 16) (hb : digitSet b ∈ commonShearFamily) :
    commonShearRow b ∈ (RegularPairConfiguration.columnInclusion 0).range :=
  ⟨cCoords (commonShearRow b), zero_shear_eq b hb⟩

end Regular

namespace Extraspecial

/-- The three independent sum rows of the extraspecial parity graph. -/
def sumBasis : Fin 3 → Fin 8 → ZMod 2 := ExtraspecialPairConfiguration.pairSumBasis

theorem exists_form_mask : ∀ phi : Fin 3 → ZMod 2,
    ∃ p : Fin 8, digitVector 3 p.val = phi := by decide +kernel

theorem columns_eq : ∀ (p : Fin 8) (j : Fin 10),
    BinaryParityGraph.columns sumBasis (digitVector 3 p.val) j = digitVector 16 (ExtraspecialPairConfiguration.columnCode p j) := by
  decide +kernel

theorem matrix_eq (p : Fin 8) :
    BinaryParityGraph.matrix sumBasis (digitVector 3 p.val) = ExtraspecialPairConfiguration.columnInclusion p := by
  apply BinaryParityGraph.matrix_eq_of_columns
  intro j
  simpa only [ExtraspecialPairConfiguration.columnInclusion, linearMapOfCodes_single] using (columns_eq p j).symm

/-- This coordinate map gives explicit preimages of the common shears. -/
def cCoords : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 10 → ZMod 2) :=
  linearMapOfCodes 10 ![0, 512, 256, 128, 64, 32, 16, 8, 7, 2, 0, 4, 0, 0, 0, 0]

theorem zero_shear_eq : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
    ExtraspecialPairConfiguration.columnInclusion 0 (cCoords (commonShearRow b)) = commonShearRow b := by
  decide +kernel

theorem zero_shear_mem (b : Fin 16) (hb : digitSet b ∈ commonShearFamily) :
    commonShearRow b ∈ (ExtraspecialPairConfiguration.columnInclusion 0).range :=
  ⟨cCoords (commonShearRow b), zero_shear_eq b hb⟩

end Extraspecial

end Erdos1162.BinaryParityGraphCommonShears

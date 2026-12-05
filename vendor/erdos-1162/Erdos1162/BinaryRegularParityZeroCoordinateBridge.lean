module

public import Erdos1162.BinaryPairCanonicalLabels
public import Erdos1162.BinaryRegularOuterCarry
public import Erdos1162.BinaryRegularParityZeroOrbitWitness
import all Erdos1162.BinaryRegularOuterCarry

/-!
# Coordinate bridge for the regular parity-zero state

Relates the parity-zero state and radical of the orbit test to the constraints of the regular outer
carry. `carryRelabel` reads a vector on the point labels through the carry's labels, and
`state_eq_carry_state` and `radical_eq_carry_radical` identify the state with the constant pair-sum
space and the radical with the relabelled parity-zero radical, by kernel-checked row changes. For
cyclic block coordinates on eight pairs, `pairCoordinates_mem_state_iff_point_state` and
`pairCoordinates_mem_radical_iff_point_radical` transfer membership to point coordinates.
-/

public section

set_option autoImplicit false

namespace Erdos1162.BinaryRegularParityZeroOrbitWitness

open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def maskProjection {p q : ℕ} (m : Fin q → BitVec p) :
    (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2) where
  toFun v i := ∑ j, (if (m i).getLsbD j.val then (1 : ZMod 2) else 0) * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

private theorem maskProjection_ker {q : ℕ} (m : Fin q → BitVec 16) :
    (maskProjection m).ker = RegularOuterCarry.annihilatorSpace m := by
  ext v
  simp only [LinearMap.mem_ker, RegularOuterCarry.annihilatorSpace, Submodule.mem_iInf]
  exact funext_iff

/-- Two linear maps that factor through each other have the same kernel. -/
private theorem ker_eq_of_comp_eq {p q r : ℕ}
    {f : (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2)} {g : (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)}
    (A : (Fin q → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (B : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2))
    (hA : A.comp f = g) (hB : B.comp g = f) : f.ker = g.ker :=
  le_antisymm (hA ▸ LinearMap.ker_le_ker_comp f A) (hB ▸ LinearMap.ker_le_ker_comp g B)

/-- The point label of each label of the regular outer carry. The carry label
`a₀ + 2a₁ + 4a₂ + 8b` belongs to the point `j + 8b` whose pair `j` has the label
`(j₀, j₀ + j₁, j₂ + j₀j₁) = a`. -/
@[expose] def carryPointLabel : Fin 16 → Fin 16 := ![0,7,2,1,4,3,6,5,8,15,10,9,12,11,14,13]

/-- A vector on the point labels, read on the labels of the regular outer carry. -/
@[expose] def carryRelabel : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) carryPointLabel

@[simp] theorem carryRelabel_apply (v : BinaryPairRows) (j : Fin 16) :
    carryRelabel v j = v (carryPointLabel j) := rfl

/-- The carry's constant pair-sum rows as sums of the rows of `projection`. -/
private def carryStateRows : Fin 8 → BitVec 8 := ![1,6,10,18,34,66,130,2]

/-- The rows of `projection` as sums of the carry's constant pair-sum rows. -/
private def stateRows : Fin 8 → BitVec 8 := ![1,128,130,132,136,144,160,192]

/-- The carry's parity-zero radical rows, read on the point labels, as sums of the rows of
`radicalProjection`. -/
private def carryRadicalRows : Fin 12 → BitVec 12 := ![15,10,6,8,16,2048,64,32,256,128,1024,512]

/-- The rows of `radicalProjection` as sums of the carry's parity-zero radical rows, read on the
point labels. -/
private def radicalRows : Fin 12 → BitVec 12 := ![13,10,14,8,16,128,64,512,256,2048,1024,32]

/-- The rows of `projection`, read on the carry's labels, as sums of the rows of `projection`. -/
private def relabelledStateRows : Fin 8 → BitVec 8 := ![1,66,64,72,68,96,80,192]

/-- The rows of `projection` as sums of its rows read on the carry's labels. -/
private def stateRelabelRows : Fin 8 → BitVec 8 := ![1,6,20,12,68,36,4,132]

private theorem carry_state_on_basis : ∀ j : Fin 16,
    ((maskProjection carryStateRows).comp projection) (Pi.single j 1) =
      maskProjection RegularOuterCarry.constantPairSumRows (Pi.single j 1) := by
  decide +kernel

private theorem state_on_basis : ∀ j : Fin 16,
    ((maskProjection stateRows).comp (maskProjection RegularOuterCarry.constantPairSumRows))
      (Pi.single j 1) = projection (Pi.single j 1) := by
  decide +kernel

private theorem carry_radical_on_basis : ∀ j : Fin 16,
    ((maskProjection carryRadicalRows).comp radicalProjection) (Pi.single j 1) =
      ((maskProjection RegularOuterCarry.parityZeroRadicalRows).comp carryRelabel)
        (Pi.single j 1) := by
  decide +kernel

private theorem radical_on_basis : ∀ j : Fin 16,
    ((maskProjection radicalRows).comp
      ((maskProjection RegularOuterCarry.parityZeroRadicalRows).comp carryRelabel))
        (Pi.single j 1) = radicalProjection (Pi.single j 1) := by
  decide +kernel

private theorem relabelled_state_on_basis : ∀ j : Fin 16,
    ((maskProjection relabelledStateRows).comp projection) (Pi.single j 1) =
      (projection.comp carryRelabel) (Pi.single j 1) := by
  decide +kernel

private theorem state_relabel_on_basis : ∀ j : Fin 16,
    ((maskProjection stateRelabelRows).comp (projection.comp carryRelabel)) (Pi.single j 1) =
      projection (Pi.single j 1) := by
  decide +kernel

private theorem carryRelabel_layer_on_basis : ∀ j : Fin 16,
    (carryRelabel.comp RegularOuterCarry.layerCoordinateMap) (Pi.single j 1) =
      (RegularOuterCarry.layerCoordinateMap.comp carryRelabel) (Pi.single j 1) := by
  decide +kernel

private theorem ext_on_basis {q : ℕ} {f g : BinaryPairRows →ₗ[ZMod 2] (Fin q → ZMod 2)}
    (h : ∀ i : Fin 16, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  apply LinearMap.pi_ext
  intro i a
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
  · simp
  · exact h i

/-- The orbit test and the carry constraints use the same parity-zero state. -/
theorem state_eq_carry_state : state = RegularOuterCarry.constantPairSumSpace := by
  unfold state
  rw [ker_eq_of_comp_eq (maskProjection carryStateRows) (maskProjection stateRows)
    (ext_on_basis carry_state_on_basis) (ext_on_basis state_on_basis)]
  exact maskProjection_ker _

/-- The parity-zero state does not change when read on the carry's labels. -/
theorem state_comap_carryRelabel : state.comap carryRelabel = state := by
  unfold state
  exact ker_eq_of_comp_eq (maskProjection stateRelabelRows) (maskProjection relabelledStateRows)
    (ext_on_basis state_relabel_on_basis) (ext_on_basis relabelled_state_on_basis)

/-- The parity-zero radical of the orbit test is that of the carry constraints, read on the
point labels. -/
theorem radical_eq_carry_radical :
    radical = RegularOuterCarry.parityZeroRadical.comap carryRelabel := by
  unfold radical
  rw [ker_eq_of_comp_eq (maskProjection carryRadicalRows) (maskProjection radicalRows)
    (ext_on_basis carry_radical_on_basis) (ext_on_basis radical_on_basis), LinearMap.ker_comp,
    maskProjection_ker]

/-- Reading on the carry's labels commutes with the change to layer coordinates. -/
theorem carryRelabel_comp_layerCoordinateMap :
    carryRelabel.comp RegularOuterCarry.layerCoordinateMap =
      RegularOuterCarry.layerCoordinateMap.comp carryRelabel :=
  ext_on_basis carryRelabel_layer_on_basis

end Erdos1162.BinaryRegularParityZeroOrbitWitness

namespace Erdos1162.CyclicBlockCoordinates

open Equiv
open BinaryRegularParityZeroOrbitWitness (state radical carryRelabel state_eq_carry_state
  radical_eq_carry_radical carryRelabel_comp_layerCoordinateMap)

private theorem physical_zero_label : ∀ i : Fin 8,
    eightPairPointIndex (i,0) = Fin.castAdd 8 i := by
  decide +kernel

private theorem physical_one_label : ∀ i : Fin 8,
    eightPairPointIndex (i,1) = Fin.natAdd 8 i := by
  decide +kernel

private theorem lowLabel_natAdd : ∀ i : Fin 8,
    RegularOuterCarry.lowLabel (Fin.natAdd 8 i) = Fin.castAdd 8 i := by
  decide +kernel

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

/-- The original zero and pair-sum rows agree with the carry's layer map
after labeling the physical points. -/
theorem pairCoordinates_eq_layerCoordinateMap (v : I → ZMod 2) :
    E.pairCoordinates v = RegularOuterCarry.layerCoordinateMap (E.octetPointCoordinates v) := by
  funext j
  refine Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) j
  · have hi : (Fin.castAdd 8 i).val < 8 := i.isLt
    rw [E.pairCoordinates_left, RegularOuterCarry.layerCoordinateMap_apply,
      RegularOuterCarry.layerCoordinates, ite_eq_left hi]
    change v (E.coordinateEquiv (i,0)) = v (E.octetPointLabels.symm (Fin.castAdd 8 i))
    rw [← physical_zero_label, E.octetPointLabels_symm_eightPairPointIndex]
  · have hi : ¬ (Fin.natAdd 8 i).val < 8 := by
      change ¬ 8 + i.val < 8
      omega
    rw [E.pairCoordinates_right, RegularOuterCarry.layerCoordinateMap_apply,
      RegularOuterCarry.layerCoordinates, ite_eq_right hi, lowLabel_natAdd]
    change v (E.coordinateEquiv (i,0)) + v (E.coordinateEquiv (i,1)) =
      v (E.octetPointLabels.symm (Fin.natAdd 8 i)) +
        v (E.octetPointLabels.symm (Fin.castAdd 8 i))
    rw [← physical_one_label, ← physical_zero_label,
      E.octetPointLabels_symm_eightPairPointIndex, E.octetPointLabels_symm_eightPairPointIndex, add_comm]

theorem pairCoordinates_mem_state_iff_point_state (v : I → ZMod 2) :
    E.pairCoordinates v ∈ state ↔ E.octetPointCoordinates v ∈ RegularOuterCarry.constantPairSumPointSpace := by
  rw [E.pairCoordinates_eq_layerCoordinateMap, state_eq_carry_state]
  rfl

theorem pairCoordinates_mem_radical_iff_point_radical (v : I → ZMod 2) :
    E.pairCoordinates v ∈ radical ↔
      carryRelabel (E.octetPointCoordinates v) ∈ RegularOuterCarry.parityZeroPointRadical := by
  rw [E.pairCoordinates_eq_layerCoordinateMap, radical_eq_carry_radical]
  exact Iff.of_eq (congrArg (· ∈ RegularOuterCarry.parityZeroRadical)
    (LinearMap.congr_fun carryRelabel_comp_layerCoordinateMap (E.octetPointCoordinates v)))

end Erdos1162.CyclicBlockCoordinates

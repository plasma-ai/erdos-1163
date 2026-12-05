module

public import Erdos1162.BinaryExtraspecialOuterCarryWords
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.BitVec
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin

/-!
# Certificate for the regular outer carry

Defines the six affine flip generators on sixteen labels, twenty-two relators fixing every label,
and signed-word offsets. If all generator-square offsets have affine pair sums and all relator
offsets lie in `constantPairSumPointSpace` (constant pair sums and even lower-layer parity), then
all square offsets lie in that space (`square_mem_constantPairSumPointSpace`). If all square offsets
lie there and all relator offsets lie in `parityZeroPointRadical`, then all square offsets lie in
that radical (`square_mem_parityZeroPointRadical`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.RegularOuterCarry

/-- The six generators of the affine flip group on `𝔽₂³ × 𝔽₂`, as maps of the sixteen
labels. The point `(a, b)` has label `a₀ + 2 a₁ + 4 a₂ + 8 b`, so the pairs are
`{j, j + 8}`. The first three are the flips `(a, b) ↦ (a, b + aₛ)` and the last three
the translations `(a, b) ↦ (a + eₛ, b)`, for `s = 0, 1, 2`. -/
@[expose] def affineFlipGenerator : Fin 6 → Fin 16 → Fin 16 := ![
  ![0,9,2,11,4,13,6,15,8,1,10,3,12,5,14,7],
  ![0,1,10,11,4,5,14,15,8,9,2,3,12,13,6,7],
  ![0,1,2,3,12,13,14,15,8,9,10,11,4,5,6,7],
  ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14],
  ![2,3,0,1,6,7,4,5,10,11,8,9,14,15,12,13],
  ![4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11]]

theorem generator_involution : ∀ i j, affineFlipGenerator i (affineFlipGenerator i j) = j := by
  decide +kernel

abbrev Letter := Fin 6 × Bool
abbrev Word := List Letter
abbrev Vector := Fin 16 → ZMod 2
abbrev Offsets := Fin 96 → ZMod 2

@[expose] def commLetters (i j : Fin 6) : Word := [(i,true),(j,true),(i,false),(j,false)]

@[expose] def squareLetters (i : Fin 6) : Word := [(i,true),(i,true)]

/-- Evaluate the permutation of the signed word, starting with its rightmost letter. -/
@[expose] def wordPoint : Word → Fin 16 → Fin 16
  | [], j => j
  | a :: t, j => affineFlipGenerator a.1 (wordPoint t j)

/-- Twenty-two relators of the affine flip group, as derived words in its six generators.
With `c = [a₀, a₃]`, whose image is the central involution `j ↔ j + 8`, they are `c c`,
then `[c, aₖ]` for `k = 0, …, 5`, then for each pair `i < j` in increasing lexicographic
order `[aᵢ, aⱼ] c⁻¹` when the commutator of the generators `i` and `j` is the central
involution and `[aᵢ, aⱼ]` otherwise. Their normal closure in the free group on six letters
is the intersection of its commutator subgroup with the kernel to the affine flip group. -/
@[expose] def relator : Fin 22 → ExtraspecialOuterCarry.DerivedWord := ![
  .mul (.comm 0 3) (.comm 0 3),
  .mul (.comm 0 3) (.conj 0 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 1 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 2 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 3 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 4 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 5 (.inv (.comm 0 3))),
  .comm 0 1,
  .comm 0 2,
  .mul (.comm 0 3) (.inv (.comm 0 3)),
  .comm 0 4,
  .comm 0 5,
  .comm 1 2,
  .comm 1 3,
  .mul (.comm 1 4) (.inv (.comm 0 3)),
  .comm 1 5,
  .comm 2 3,
  .comm 2 4,
  .mul (.comm 2 5) (.inv (.comm 0 3)),
  .comm 3 4,
  .comm 3 5,
  .comm 4 5]

/-- Each relator fixes every label. -/
theorem wordPoint_relator_letters : ∀ (r : Fin 22) (j : Fin 16),
    wordPoint (relator r).letters j = j := by
  decide +kernel

/-- Store the offset of each positive lift by its destination label. -/
@[expose] def packSourceOffsets (x : Fin 6 → Vector) : Offsets := fun k =>
  let p := (finProdFinEquiv (m := 6) (n := 16)).symm k
  x p.1 (affineFlipGenerator p.1 p.2)

@[simp] theorem packSourceOffsets_apply (x : Fin 6 → Vector) (i : Fin 6) (j : Fin 16) :
    packSourceOffsets x (finProdFinEquiv (i,j)) = x i (affineFlipGenerator i j) := by
  simp [packSourceOffsets]

@[expose] def letterCoordinate (a : Letter) (j : Fin 16) : Fin 96 :=
  finProdFinEquiv (a.1, if a.2 then affineFlipGenerator a.1 j else j)

@[simp] theorem packSourceOffsets_letterCoordinate (x : Fin 6 → Vector) (a : Letter) (j : Fin 16) :
    packSourceOffsets x (letterCoordinate a j) = x a.1 (if a.2 then j else affineFlipGenerator a.1 j) := by
  rw [letterCoordinate, packSourceOffsets_apply]
  cases a.2
  · rfl
  · simp [generator_involution]

/-- The binary offset of a signed word in destination coordinates. -/
@[expose] def wordOffset : Word → Offsets → Vector
  | [], _, _ => 0
  | a :: t, x, j => wordOffset t x j + x (letterCoordinate a (wordPoint t j))

@[expose] def lowLabel (j : Fin 16) : Fin 16 := ⟨j.val - 8, by omega⟩

/-- Keep the first eight offset coordinates and record the pair sums in the last eight. -/
@[expose] def layerCoordinates (v : Vector) (j : Fin 16) : ZMod 2 :=
  if j.val < 8 then v j else v j + v (lowLabel j)

@[expose] def squareOffset (i : Fin 6) (x : Offsets) : Vector :=
  layerCoordinates (wordOffset (squareLetters i) x)

/-- The linear change from point offsets to layer coordinates. -/
@[expose] def layerCoordinateMap : Vector →ₗ[ZMod 2] Vector where
  toFun := layerCoordinates
  map_add' x y := by
    funext j
    by_cases h : j.val < 8
    · simp [layerCoordinates, h]
    · simp only [layerCoordinates, h, ite_false, Pi.add_apply]
      ac_rfl
  map_smul' c x := by
    funext j
    by_cases h : j.val < 8
    · simp [layerCoordinates, h]
    · simp [layerCoordinates, h, mul_add]

@[simp] theorem layerCoordinateMap_apply (v : Vector) (j : Fin 16) :
    layerCoordinateMap v j = layerCoordinates v j := rfl

private def coord {n : ℕ} (a : BitVec n) (i : Fin n) : ZMod 2 :=
  if a.getLsbD i.val then 1 else 0

private def dot {n : ℕ} (a : BitVec n) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, coord a i * x i

private def rowFunctional (a : BitVec 16) : Vector →ₗ[ZMod 2] ZMod 2 where
  toFun := dot a
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [dot, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- The module cut out by the given row functionals in layer coordinates. -/
def annihilatorSpace {n : ℕ} (rows : Fin n → BitVec 16) : Submodule (ZMod 2) Vector :=
  ⨅ i, (rowFunctional (rows i)).ker

private theorem mem_annihilatorSpace {n : ℕ} (rows : Fin n → BitVec 16) (v : Vector) :
    v ∈ annihilatorSpace rows ↔ ∀ i, dot (rows i) v = 0 := by
  simp only [annihilatorSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

/-- Functionals in layer coordinates cutting out the vectors whose pair sums form an affine
function of the pairs: the constant function and the three coordinate functions of `𝔽₂³`,
evaluated on the pair sums. The affine functions on `𝔽₂³` form their own annihilator. -/
@[expose] def affinePairSumRows : Fin 4 → BitVec 16 := ![65280,43520,52224,61440]

/-- The vectors in layer coordinates whose pair sums form an affine function of the pairs
(dimension twelve). -/
abbrev affinePairSumSpace := annihilatorSpace affinePairSumRows

/-- The vectors of `𝔽₂¹⁶` whose pair sums form an affine function of the pairs. -/
abbrev affinePairSumPointSpace := affinePairSumSpace.comap layerCoordinateMap

/-- Functionals in layer coordinates cutting out the vectors whose pair sums are all equal
and whose lower values sum to zero: the sum of the lower values, then the sum of the pair
sums of the pairs `0` and `j`, for `j = 1, …, 7`. -/
@[expose] def constantPairSumRows : Fin 8 → BitVec 16 :=
  ![255,768,1280,2304,4352,8448,16640,33024]

/-- The vectors in layer coordinates whose pair sums are all equal and whose lower values
sum to zero (dimension eight). -/
abbrev constantPairSumSpace := annihilatorSpace constantPairSumRows

/-- The vectors of `𝔽₂¹⁶` whose pair sums are all equal and whose lower values sum to zero. -/
abbrev constantPairSumPointSpace := constantPairSumSpace.comap layerCoordinateMap

@[expose] def parityZeroRadicalRows : Fin 12 → BitVec 16 := ![255,170,204,240,256,512,1024,2048,4096,8192,16384,32768]

abbrev parityZeroRadical := annihilatorSpace parityZeroRadicalRows

abbrev parityZeroPointRadical := parityZeroRadical.comap layerCoordinateMap

private theorem coord_xor {n : ℕ} (a b : BitVec n) (i : Fin n) :
    coord (a ^^^ b) i = coord a i + coord b i := by
  cases ha : a.getLsbD i.val <;> cases hb : b.getLsbD i.val <;>
    simp only [coord, BitVec.getLsbD_xor, ha, hb] <;> decide

private theorem dot_xor (a b : BitVec 96) (x : Offsets) :
    dot (a ^^^ b) x = dot a x + dot b x := by
  simp only [dot, coord_xor, add_mul, Finset.sum_add_distrib]

private theorem dot_zero (x : Offsets) : dot (0 : BitVec 96) x = 0 := by
  simp [dot, coord]

private theorem dot_twoPow (i : Fin 96) (x : Offsets) : dot (BitVec.twoPow 96 i.val) x = x i := by
  rw [dot, Finset.sum_eq_single i]
  · simp [coord, i.isLt]
  · intro j _ hj
    have hji : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp [coord, hji]
  · simp

private def packedSum : List (BitVec 96) → BitVec 96
  | [] => 0
  | row :: rest => row ^^^ packedSum rest

private theorem dot_packedSum (rows : List (BitVec 96)) (x : Offsets) :
    dot (packedSum rows) x = (rows.map fun r => dot r x).sum := by
  induction rows with
  | nil => exact dot_zero x
  | cons r l ih => simp [packedSum, dot_xor, ih]

private def wordRow : Word → Fin 16 → BitVec 96
  | [], _ => 0
  | a :: t, j => wordRow t j ^^^ BitVec.twoPow 96 (letterCoordinate a (wordPoint t j)).val

private theorem dot_wordRow (w : Word) (x : Offsets) (j : Fin 16) :
    dot (wordRow w j) x = wordOffset w x j := by
  induction w with
  | nil => exact dot_zero x
  | cons a t ih => simp [wordRow, wordOffset, dot_xor, dot_twoPow, ih]

private def layerRow (w : Word) (j : Fin 16) : BitVec 96 :=
  if j.val < 8 then wordRow w j else wordRow w j ^^^ wordRow w (lowLabel j)

private theorem dot_layerRow (w : Word) (x : Offsets) (j : Fin 16) :
    dot (layerRow w j) x = layerCoordinates (wordOffset w x) j := by
  by_cases h : j.val < 8 <;> simp [layerRow, layerCoordinates, h, dot_xor, dot_wordRow]

private def constraintRow (w : Word) (mask : BitVec 16) : BitVec 96 :=
  packedSum (List.ofFn fun j : Fin 16 => if mask.getLsbD j.val then layerRow w j else 0)

private theorem dot_constraintRow (w : Word) (mask : BitVec 16) (x : Offsets) :
    dot (constraintRow w mask) x = dot mask (layerCoordinates (wordOffset w x)) := by
  rw [constraintRow, dot_packedSum, List.map_ofFn, List.sum_ofFn, dot]
  apply Finset.sum_congr rfl
  intro j _
  cases h : mask.getLsbD j.val
  · simpa only [Function.comp_apply, coord, h, Bool.false_eq_true, ite_false, zero_mul]
      using dot_zero x
  · simp [coord, h, dot_layerRow]

/-- The lists give the input rows whose XOR equals each square test. -/
private def fullConstantWitness : Fin 6 → Fin 8 → List (Fin 200) :=
  ![
    ![[68, 108], [], [], [], [], [], [], []],
    ![[40, 132], [], [], [], [], [], [], []],
    ![[48, 154], [], [], [], [], [], [], []],
    ![[], [], [13, 152], [13, 152], [13, 128], [13, 128], [13, 128, 152], [13, 128, 152]],
    ![[], [18, 160], [], [18, 160], [18, 104], [18, 104, 160], [18, 104], [18, 104, 160]],
    ![[], [23, 144], [23, 112], [23, 112, 144], [], [23, 144], [23, 112], [23, 112, 144]]]

private def parityZeroWitness : Fin 6 → Fin 12 → List (Fin 312) :=
  ![
    ![[0], [0], [49, 73, 124, 133], [49, 85, 112, 145], [], [], [], [], [], [], [], []],
    ![[8], [49, 124, 134], [8], [86, 194], [], [], [], [], [], [], [], []],
    ![[16], [49, 112, 147], [75, 195], [16], [], [], [], [], [], [], [], []],
    ![[], [278], [], [], [30, 207], [30, 207], [26, 30, 207], [26, 30, 207], [28, 30, 207],
      [28, 30, 207], [207], [207]],
    ![[], [], [277], [], [37, 171], [33, 37, 171], [37, 171], [33, 37, 171], [36, 37, 171],
      [171], [36, 37, 171], [171]],
    ![[], [], [], [289], [43, 182], [41, 43, 182], [42, 43, 182], [182], [43, 182],
      [41, 43, 182], [42, 43, 182], [182]]]

private theorem square_carry_of_certificate {n q : ℕ} (x : Offsets) (rows : Fin q → BitVec 16)
    (input : Fin n → BitVec 96) (witness : Fin 6 → Fin q → List (Fin n))
    (hchecked : ∀ i j, packedSum ((witness i j).map input) = constraintRow (squareLetters i) (rows j))
    (hinput : ∀ k, dot (input k) x = 0) : ∀ i, squareOffset i x ∈ annihilatorSpace rows := by
  intro i
  apply (mem_annihilatorSpace rows _).mpr
  intro j
  change dot (rows j) (layerCoordinates (wordOffset (squareLetters i) x)) = 0
  rw [← dot_constraintRow, ← hchecked, dot_packedSum, List.map_map]
  simp [Function.comp_def, hinput]

/-- The inputs of the first certificate: the affine pair-sum constraints of the six
squares, then the constant pair-sum constraints of the twenty-two relators. -/
private def fullConstantInput (k : Fin 200) : BitVec 96 :=
  if h : k.val < 24 then
    constraintRow (squareLetters ⟨k.val / 4, by omega⟩) (affinePairSumRows ⟨k.val % 4, by omega⟩)
  else
    constraintRow (relator ⟨(k.val - 24) / 8, by have := k.isLt; omega⟩).letters
      (constantPairSumRows ⟨(k.val - 24) % 8, by omega⟩)

/-- The inputs of the second certificate: the constant pair-sum constraints of the six
squares, then the third-subspace constraints of the twenty-two relators. -/
private def parityZeroInput (k : Fin 312) : BitVec 96 :=
  if h : k.val < 48 then
    constraintRow (squareLetters ⟨k.val / 8, by omega⟩) (constantPairSumRows ⟨k.val % 8, by omega⟩)
  else
    constraintRow (relator ⟨(k.val - 48) / 12, by have := k.isLt; omega⟩).letters
      (parityZeroRadicalRows ⟨(k.val - 48) % 12, by omega⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem fullConstantWitness_checked : ∀ i j,
    packedSum ((fullConstantWitness i j).map fullConstantInput) =
      constraintRow (squareLetters i) (constantPairSumRows j) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem parityZeroWitness_checked : ∀ i j,
    packedSum ((parityZeroWitness i j).map parityZeroInput) =
      constraintRow (squareLetters i) (parityZeroRadicalRows j) := by
  decide +kernel

/-- If every square displacement has affine pair sums and every relator displacement lies
in the constant pair-sum space, then every square displacement lies in the constant
pair-sum space. Displacements are taken from the offsets `x` of lifts of the six
generators. -/
theorem square_mem_constantPairSumPointSpace (x : Fin 6 → Vector)
    (hsquare : ∀ i, wordOffset (squareLetters i) (packSourceOffsets x) ∈ affinePairSumPointSpace)
    (hrelator : ∀ r, wordOffset (relator r).letters (packSourceOffsets x) ∈
      constantPairSumPointSpace) :
    ∀ i, wordOffset (squareLetters i) (packSourceOffsets x) ∈ constantPairSumPointSpace := by
  have hinput (k : Fin 200) : dot (fullConstantInput k) (packSourceOffsets x) = 0 := by
    unfold fullConstantInput
    split_ifs
    · rw [dot_constraintRow]
      exact (mem_annihilatorSpace _ _).mp (Submodule.mem_comap.mp (hsquare _)) _
    · rw [dot_constraintRow]
      exact (mem_annihilatorSpace _ _).mp (Submodule.mem_comap.mp (hrelator _)) _
  intro i
  exact Submodule.mem_comap.mpr (square_carry_of_certificate (packSourceOffsets x)
    constantPairSumRows fullConstantInput fullConstantWitness fullConstantWitness_checked
    hinput i)

/-- If every square displacement lies in the constant pair-sum space and every relator
displacement in the third subspace, whose pair sums vanish and whose lower values form an
affine function of the pairs, then every square displacement lies in the third subspace. -/
theorem square_mem_parityZeroPointRadical (x : Fin 6 → Vector)
    (hsquare : ∀ i, wordOffset (squareLetters i) (packSourceOffsets x) ∈
      constantPairSumPointSpace)
    (hrelator : ∀ r, wordOffset (relator r).letters (packSourceOffsets x) ∈
      parityZeroPointRadical) :
    ∀ i, wordOffset (squareLetters i) (packSourceOffsets x) ∈ parityZeroPointRadical := by
  have hinput (k : Fin 312) : dot (parityZeroInput k) (packSourceOffsets x) = 0 := by
    unfold parityZeroInput
    split_ifs
    · rw [dot_constraintRow]
      exact (mem_annihilatorSpace _ _).mp (Submodule.mem_comap.mp (hsquare _)) _
    · rw [dot_constraintRow]
      exact (mem_annihilatorSpace _ _).mp (Submodule.mem_comap.mp (hrelator _)) _
  intro i
  exact Submodule.mem_comap.mpr (square_carry_of_certificate (packSourceOffsets x)
    parityZeroRadicalRows parityZeroInput parityZeroWitness parityZeroWitness_checked
    hinput i)

/-- info: 'Erdos1162.RegularOuterCarry.square_mem_constantPairSumPointSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_mem_constantPairSumPointSpace

/-- info: 'Erdos1162.RegularOuterCarry.square_mem_parityZeroPointRadical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_mem_parityZeroPointRadical

end Erdos1162.RegularOuterCarry

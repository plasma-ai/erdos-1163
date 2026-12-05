module

public import Erdos1162.BinaryRegularOuterCarryLifts
public import Erdos1162.AffineFlipRelatorCommutator
public import Erdos1162.BinaryOutsideSquareRank
import Mathlib.Tactic

/-!
# Extra rank from the regular outer carry

For a 2-group `U` with cyclic coordinates on sixteen pairs, let `K` be the block kernel and `N` an
index-two normal subgroup containing `K`. Assume the six affine flip generators lift to `U` and
generate the block group, the relative Burnside denominator of `K` is the intersection of `K` with
that of `N`, and the normal spaces of `K` and its denominator form one of the two regular cases.
Then `normalGen_succ_le_rank_of_regular_outer_carry` gives
`normalGenerationNumber N + 1 ≤ Group.rank U`.
-/

public section

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

open RegularOuterCarry

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

/-- The checked regular square-carry packet implies the actual extra rank for
an index-two normal containing the pair kernel. -/
theorem normalGen_succ_le_rank_of_regular_outer_carry
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] (hKN : F.blockKernel ≤ N) (hIndex : N.index = 2)
    (hDen : relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator N ⊓ F.blockKernel)
    (u : Fin 6 → U) (hu : ∀ j q, F.blockPerm (u j) q = affineFlipGenerator j q)
    (hGen : Subgroup.closure (Set.range fun j => F.blockPerm.rangeRestrict (u j)) = ⊤)
    (hCase : (F.normalSpace F.blockKernel le_rfl = constantPairSumPointSpace ∧
        F.normalSpace (relativeBurnsideDenominator F.blockKernel) (relativeBurnsideDenominator_le _) = parityZeroPointRadical) ∨
      (F.normalSpace F.blockKernel le_rfl = affinePairSumPointSpace ∧
        F.normalSpace (relativeBurnsideDenominator F.blockKernel) (relativeBurnsideDenominator_le _) = constantPairSumPointSpace)) :
    normalGenerationNumber N + 1 ≤ Group.rank U := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  let M := F.normalSpace K le_rfl
  let R := F.normalSpace D hDK
  let x (j : Fin 6) := F.displacement (u j)
  have hSquareOffset (j : Fin 6) :
      F.displacement ((u j)^2) = wordOffset (squareLetters j) (packSourceOffsets x) := by
    have h := funext (F.regularOuterOffset_evalSignedWord u hu (squareLetters j))
    rwa [show ExtraspecialOuterCarry.evalSignedWord u (squareLetters j) = (u j)^2 by
      simp [squareLetters,ExtraspecialOuterCarry.evalSignedWord,pow_two]] at h
  have hSquare (j : Fin 6) : wordOffset (squareLetters j) (packSourceOffsets x) ∈ M := by
    rw [← hSquareOffset j]
    exact ⟨⟨(u j)^2,F.regularOuterSquare_mem_ker u hu j⟩,rfl⟩
  have hRelator (r : Fin 22) : wordOffset ((relator r).letters) (packSourceOffsets x) ∈ R := by
    let a := ExtraspecialOuterCarry.evalSignedWord u ((relator r).letters)
    have haK : a ∈ K := F.regularOuterRelator_mem_ker u hu r
    have haD : a ∈ D := by
      change a ∈ relativeBurnsideDenominator F.blockKernel
      rw [hDen]
      exact ⟨(commutator_le_relativeBurnside_of_index_two N hIndex)
        (evalSignedWord_relator_letters_mem_commutator u r),haK⟩
    have hl := funext (F.regularOuterOffset_evalSignedWord u hu ((relator r).letters))
    change F.displacement a = wordOffset ((relator r).letters) (packSourceOffsets x) at hl
    rw [← hl]
    exact ⟨⟨a,haD⟩,rfl⟩
  have hCarry (j : Fin 6) : wordOffset (squareLetters j) (packSourceOffsets x) ∈ R := by
    rcases hCase with ⟨hM,hR⟩ | ⟨hM,hR⟩
    · change M = constantPairSumPointSpace at hM
      change R = parityZeroPointRadical at hR
      rw [hR]
      exact square_mem_parityZeroPointRadical x (by simpa only [hM] using hSquare)
        (by simpa only [hR] using hRelator) j
    · change M = affinePairSumPointSpace at hM
      change R = constantPairSumPointSpace at hR
      rw [hR]
      exact square_mem_constantPairSumPointSpace x (by simpa only [hM] using hSquare)
        (by simpa only [hR] using hRelator) j
  apply F.normalGen_succ_le_rank_of_index_two_top_lifts hU N hKN hIndex u hGen
  intro j
  have hc := hCarry j
  rw [← hSquareOffset j] at hc
  change ∃ d : D, F.displacement d.val = F.displacement ((u j)^2) at hc
  obtain ⟨d,hd⟩ := hc
  have he : (⟨d.val,hDK d.property⟩ : K) = ⟨(u j)^2,F.regularOuterSquare_mem_ker u hu j⟩ :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hd)
  have he' : d.val = (u j)^2 := congrArg (fun k : K => k.val) he
  exact he' ▸ d.property

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGen_succ_le_rank_of_regular_outer_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_succ_le_rank_of_regular_outer_carry

end Erdos1162.CyclicBlockCoordinates

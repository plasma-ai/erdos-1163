module

public import Erdos1162.BinaryRegularOuterCarry
public import Erdos1162.BinaryRegularParityZeroCoordinateBridge
public import Erdos1162.BinaryAugmentationGenerators
public import Erdos1162.BinaryRankTenSplitRows
public import Erdos1162.BinaryPairCanonicalLabels
public import Erdos1162.BinaryPairReindexFlipSpace
import all Erdos1162.BinaryRegularOuterCarry

/-!
# Full-constant state and radical of the regular outer carry

Twelve explicit columns span the full-constant point state and eight span its radical in the affine
carry numbering. A vector belongs to the state exactly when its pair sums belong to the regular
inner kernel (`affinePairSumPointSpace_eq_comap_innerKernel`). For outer coordinates on sixteen
blocks, if the six affine flip generators lift and generate the top and the outer kernel has the
state as its flip space, the relative Burnside denominator of that kernel has the radical as its
flip space (`normalSpace_relativeDenominator_eq_constantPairSumPointSpace`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.RegularOuterCarry

open Equiv BinaryPermutationGeneration

/-- The 12 state columns in the affine carry numbering. The first four have affine pair sums
and vanish on the lower labels. The remaining eight are the pair constants. -/
def fullConstantStateColumnMasks : Fin 12 → ℕ :=
  ![65280,43520,52224,61440,32896,16448,8224,4112,2056,1028,514,257]

/-- The 8 radical columns in the same point order. -/
def fullConstantRadicalColumnMasks : Fin 8 → ℕ :=
  ![65280,33153,16705,8481,4369,2313,1285,771]

def fullConstantStateColumns (j : Fin 12) : Vector := digitVector 16 (fullConstantStateColumnMasks j)

def fullConstantRadicalColumns (j : Fin 8) : Vector := digitVector 16 (fullConstantRadicalColumnMasks j)

private def pointChecks {n : ℕ} (rows : Fin n → BitVec 16) : Vector →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.pi fun j => (rowFunctional (rows j)).comp layerCoordinateMap

private theorem pointChecks_ker {n : ℕ} (rows : Fin n → BitVec 16) :
    (pointChecks rows).ker = (annihilatorSpace rows).comap layerCoordinateMap := by
  ext v
  rw [LinearMap.mem_ker,Submodule.mem_comap,mem_annihilatorSpace,funext_iff]
  rfl

private theorem range_eq_ker_of_projection {d m n : ℕ}
    (D : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2))
    (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (A : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (C : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2))
    (hD : A.comp D = 0) (hDC : D.comp L + C.comp A = LinearMap.id) : D.range = A.ker := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hD a)
  · intro v hv
    refine ⟨L v,?_⟩
    have he := DFunLike.congr_fun hDC v
    change D (L v) + C (A v) = v at he
    rwa [LinearMap.mem_ker.mp hv,map_zero,add_zero] at he

private def stateCoordinates : Vector →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
  linearMapOfCodes 12 ![2048,1024,512,265,128,69,35,30,0,0,0,9,0,5,3,14]

private def radicalCoordinates : Vector →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  linearMapOfCodes 8 ![0,128,64,32,16,8,4,3,0,0,0,0,0,0,0,1]

private def stateQuotientSection : (Fin 4 → ZMod 2) →ₗ[ZMod 2] Vector :=
  linearMapOfCodes 16 ![256,768,1280,4352]

private def radicalQuotientSection : (Fin 8 → ZMod 2) →ₗ[ZMod 2] Vector :=
  linearMapOfCodes 16 ![257,512,1024,2048,4096,8192,16384,32512]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The point columns in the affine carry numbering span exactly the packed full-constant state. -/
theorem affinePairSumPointSpace_eq_span :
    affinePairSumPointSpace = Submodule.span (ZMod 2) (Set.range fullConstantStateColumns) := by
  let D : (Fin 12 → ZMod 2) →ₗ[ZMod 2] Vector := linearMapOfCodes 16 fullConstantStateColumnMasks
  have hD : (pointChecks affinePairSumRows).comp D = 0 := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hI : D.comp stateCoordinates + stateQuotientSection.comp (pointChecks affinePairSumRows) =
      LinearMap.id := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hker : (pointChecks affinePairSumRows).ker = affinePairSumPointSpace := pointChecks_ker _
  rw [← hker, ← range_eq_ker_of_projection D _ _ _ hD hI]
  exact range_linearMapOfCodes 16 fullConstantStateColumnMasks

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The point columns in the affine carry numbering span exactly the packed full-constant radical. -/
theorem constantPairSumPointSpace_eq_span :
    constantPairSumPointSpace = Submodule.span (ZMod 2) (Set.range fullConstantRadicalColumns) := by
  let D : (Fin 8 → ZMod 2) →ₗ[ZMod 2] Vector := linearMapOfCodes 16 fullConstantRadicalColumnMasks
  have hD : (pointChecks constantPairSumRows).comp D = 0 := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hI : D.comp radicalCoordinates + radicalQuotientSection.comp (pointChecks constantPairSumRows) =
      LinearMap.id := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hker : (pointChecks constantPairSumRows).ker = constantPairSumPointSpace := pointChecks_ker _
  rw [← hker, ← range_eq_ker_of_projection D _ _ _ hD hI]
  exact range_linearMapOfCodes 16 fullConstantRadicalColumnMasks

/-- The affine carry pair number of a K33 pair. -/
def carryPairLabel (j : Fin 8) : Fin 8 :=
  ⟨((pairLabel j 0).val + 2 * (pairLabel j 1).val + 4 * (pairLabel j 2).val) % 8,
    Nat.mod_lt _ (by decide)⟩

/-- Relabel the sixteen physical points from the K33 numbering to the affine carry numbering,
keeping the fibre coordinate. The pair with label `j` goes to the binary code of `pairLabel j`. -/
def carryPointLabels : Fin 16 ≃ Fin 16 where
  toFun q := let (j,b) := eightPairPointIndex.symm q
    eightPairPointIndex (carryPairLabel j,b)
  invFun := BinaryRegularParityZeroOrbitWitness.carryPointLabel
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Pair sums read from the affine carry point numbering and indexed by the K33 pairs. -/
def pointPairSum : Vector →ₗ[ZMod 2] BinaryEightRows where
  toFun v i := v (Fin.castAdd 8 (carryPairLabel i)) + v (Fin.natAdd 8 (carryPairLabel i))
  map_add' x y := by
    funext i
    exact add_add_add_comm _ _ _ _
  map_smul' c v := by
    funext i
    exact (mul_add c _ _).symm

/-- The affine carry constraints applied to pair sums in the K33 numbering. -/
private def sumLayerChecks : BinaryEightRows →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  linearMapOfCodes 4 ![1,7,5,11,9,15,13,3]

private theorem sumLayerChecks_ker : sumLayerChecks.ker = BinaryRankTenSplitRows.Regular.innerKernel := by
  let D : (Fin 4 → ZMod 2) →ₗ[ZMod 2] BinaryEightRows := linearMapOfCodes 8 ![135,75,45,30]
  let L : BinaryEightRows →ₗ[ZMod 2] (Fin 4 → ZMod 2) := linearMapOfCodes 4 ![0,0,0,0,8,4,2,1]
  let C : (Fin 4 → ZMod 2) →ₗ[ZMod 2] BinaryEightRows := linearMapOfCodes 8 ![1,6,5,15]
  have hD : sumLayerChecks.comp D = 0 := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hI : D.comp L + C.comp sumLayerChecks = LinearMap.id := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  exact (range_eq_ker_of_projection D L sumLayerChecks C hD hI).symm

/-- Membership in the full-constant point state depends only on the pair sums,
which must belong to the literal regular inner kernel. -/
theorem affinePairSumPointSpace_eq_comap_innerKernel :
    affinePairSumPointSpace = BinaryRankTenSplitRows.Regular.innerKernel.comap pointPairSum := by
  have hchecks : sumLayerChecks.comp pointPairSum = pointChecks affinePairSumRows := by
    apply (Pi.basisFun _ _).ext
    simp only [Pi.basisFun_apply]
    decide +kernel
  have hker : (pointChecks affinePairSumRows).ker = affinePairSumPointSpace := pointChecks_ker _
  rw [← hker,← hchecks,LinearMap.ker_comp,sumLayerChecks_ker]

theorem mem_affinePairSumPointSpace_iff_pairSum (v : Vector) :
    v ∈ affinePairSumPointSpace ↔ pointPairSum v ∈ BinaryRankTenSplitRows.Regular.innerKernel := by
  rw [affinePairSumPointSpace_eq_comap_innerKernel,Submodule.mem_comap]

private theorem carryPointLabels_zero : ∀ i : Fin 8,
    carryPointLabels (eightPairPointIndex (i,0)) = Fin.castAdd 8 (carryPairLabel i) := by
  decide +kernel

private theorem carryPointLabels_one : ∀ i : Fin 8,
    carryPointLabels (eightPairPointIndex (i,1)) = Fin.natAdd 8 (carryPairLabel i) := by
  decide +kernel

private theorem pointPairSum_carryPointCoordinates {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (v : I → ZMod 2) :
    pointPairSum (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (E.octetPointLabels.trans carryPointLabels).symm v) = E.pairSum v := by
  funext i
  change v ((E.octetPointLabels.trans carryPointLabels).symm (Fin.castAdd 8 (carryPairLabel i))) +
    v ((E.octetPointLabels.trans carryPointLabels).symm (Fin.natAdd 8 (carryPairLabel i))) =
    v (E.coordinateEquiv (i,0)) + v (E.coordinateEquiv (i,1))
  rw [← carryPointLabels_zero, ← carryPointLabels_one]
  simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    E.octetPointLabels_symm_eightPairPointIndex]

/-- A space with all pair constants and the regular inner kernel as its
pair-sum layer is the exact full-constant state in the affine carry numbering. -/
theorem map_carryPointCoordinates_eq_affinePairSumPointSpace_of_pair_layers
    {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))
    (M : Submodule (ZMod 2) (I → ZMod 2))
    (hL : E.pairConstantLayer M = ⊤) (hS : E.pairSumLayer M = BinaryRankTenSplitRows.Regular.innerKernel) :
    M.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
      (E.octetPointLabels.trans carryPointLabels).symm).toLinearMap = affinePairSumPointSpace := by
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (E.octetPointLabels.trans carryPointLabels).symm
  have hw (v : I → ZMod 2) : v ∈ M ↔ E.pairSum v ∈ BinaryRankTenSplitRows.Regular.innerKernel := by
    rw [← hS]
    constructor
    · exact fun hv => Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    · rintro ⟨w,hw,he⟩
      have hz : v-w ∈ E.pairSum.ker := by
        rw [LinearMap.mem_ker,map_sub,he,sub_self]
      rw [E.pairSum_ker_eq_range_pairConstant] at hz
      obtain ⟨q,hq⟩ := hz
      have hqL : q ∈ E.pairConstantLayer M := hL.symm ▸ Submodule.mem_top
      have hk : v-w ∈ M := hq ▸ hqL
      simpa only [sub_add_cancel] using M.add_mem hk hw
  ext v
  rw [mem_affinePairSumPointSpace_iff_pairSum]
  constructor
  · rintro ⟨w,hw',rfl⟩
    change pointPairSum (L w) ∈ _
    rw [pointPairSum_carryPointCoordinates]
    exact (hw w).mp hw'
  · intro hv
    let w := L.symm v
    have he : L w = v := L.apply_symm_apply v
    refine Submodule.mem_map.mpr ⟨w,(hw w).mpr ?_,he⟩
    rw [← pointPairSum_carryPointCoordinates,he]
    exact hv

/-- The actual outer flip space becomes the packed full-constant state
after numbering the physical points of its split regular top in affine carry order. -/
theorem normalSpace_reindexBlocks_eq_affinePairSumPointSpace_of_pair_layers
    {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (B : Subgroup U) (hB : B ≤ F.blockKernel)
    (hL : E.pairConstantLayer (F.normalSpace B hB) = ⊤)
    (hS : E.pairSumLayer (F.normalSpace B hB) = BinaryRankTenSplitRows.Regular.innerKernel) :
    (F.relabelBlocks (E.octetPointLabels.trans carryPointLabels)).normalSpace B
      ((F.top_ker_reindexBlocks (E.octetPointLabels.trans carryPointLabels)).symm ▸ hB) = affinePairSumPointSpace :=
  (F.normalSpace_reindexBlocks (E.octetPointLabels.trans carryPointLabels) B hB).trans
    (map_carryPointCoordinates_eq_affinePairSumPointSpace_of_pair_layers E _ hL hS)

private def columnDisplacement (i : Fin 6) (j : Fin 12) : Vector :=
  fun x => fullConstantStateColumns j (affineFlipGenerator i x) + fullConstantStateColumns j x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem displacements_in_radical : ∀ i j,
    pointChecks constantPairSumRows (columnDisplacement i j) = 0 := by
  decide +kernel

private def radicalWitness (j : Fin 8) : List (Fin 6 × Fin 12) := ![
  [(3,1)], [(0,2),(3,10),(4,8)], [(4,9),(5,5)], [(3,10),(5,6)],
  [(5,7)], [(3,10),(4,8)], [(4,9)], [(3,10)] ] j

private theorem radicalWitness_checked : ∀ j : Fin 8,
    ((radicalWitness j).map fun p => columnDisplacement p.1 p.2).sum = fullConstantRadicalColumns j := by
  decide +kernel

private theorem shift_eq_affineFlipGenerator {G : Subgroup (Perm (Fin 16))} (g : Fin 6 → G)
    (hg : ∀ i x, (g i).val x = affineFlipGenerator i x) (i : Fin 6) (v : Vector) :
    shift (g i) v = fun x => v (affineFlipGenerator i x) := by
  funext x
  change v (((g i)⁻¹ : G).val x) = v (affineFlipGenerator i x)
  apply congrArg v
  apply (g i).val.injective
  change (g i).val ((g i).val.symm x) = (g i).val (affineFlipGenerator i x)
  rw [Equiv.apply_symm_apply,hg,generator_involution]

/-- The actual six regular generators give precisely the model radical
as the augmentation of the full-constant point state. -/
theorem binaryAugmentation_affinePairSumPointSpace_eq_radical_of_generators
    {G : Subgroup (Perm (Fin 16))} (g : Fin 6 → G)
    (hg : ∀ i x, (g i).val x = affineFlipGenerator i x)
    (hGen : Subgroup.closure (Set.range g) = ⊤)
    (hStable : Stable G affinePairSumPointSpace) :
    binaryAugmentation G affinePairSumPointSpace = constantPairSumPointSpace := by
  apply le_antisymm
  · apply binaryAugmentation_le_of_spanning_displacements hStable g hGen fullConstantStateColumns
      affinePairSumPointSpace_eq_span.symm
    intro i j
    have hker : (pointChecks constantPairSumRows).ker = constantPairSumPointSpace := pointChecks_ker _
    rw [shift_eq_affineFlipGenerator g hg,← hker]
    exact LinearMap.mem_ker.mpr (displacements_in_radical i j)
  · rw [constantPairSumPointSpace_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [← radicalWitness_checked j]
    apply (binaryAugmentation G affinePairSumPointSpace).toAddSubmonoid.list_sum_mem
    intro x hx
    obtain ⟨⟨i,k⟩,_,rfl⟩ := List.mem_map.mp hx
    have hw : fullConstantStateColumns k ∈ affinePairSumPointSpace := by
      rw [affinePairSumPointSpace_eq_span]
      exact Submodule.subset_span ⟨k,rfl⟩
    change columnDisplacement i k ∈ binaryAugmentation G affinePairSumPointSpace
    unfold columnDisplacement
    have he := shift_eq_affineFlipGenerator g hg i (fullConstantStateColumns k)
    change (fun x => (fun y => fullConstantStateColumns k (affineFlipGenerator i y)) x +
      fullConstantStateColumns k x) ∈ _
    rw [← he]
    exact Submodule.subset_span ⟨⟨g i, ⟨fullConstantStateColumns k,hw⟩⟩, rfl⟩

/-- For the actual outer action, the relative denominator has precisely
the checked full-constant radical as its flip space. -/
theorem normalSpace_relativeDenominator_eq_constantPairSumPointSpace
    {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
    (u : Fin 6 → U) (hu : ∀ j q, F.blockPerm (u j) q = affineFlipGenerator j q)
    (hGen : Subgroup.closure (Set.range fun j => F.blockPerm.rangeRestrict (u j)) = ⊤)
    (hM : F.normalSpace F.blockKernel le_rfl = affinePairSumPointSpace) :
    F.normalSpace (relativeBurnsideDenominator F.blockKernel) (relativeBurnsideDenominator_le _) =
      constantPairSumPointSpace := by
  have hS := F.normalSpace_stable F.blockKernel le_rfl
  rw [hM] at hS
  rw [F.normalSpace_relativeDenominator_eq_augmentation F.blockKernel le_rfl,hM]
  exact binaryAugmentation_affinePairSumPointSpace_eq_radical_of_generators
    (fun j => F.blockPerm.rangeRestrict (u j)) hu hGen hS

/-- info: 'Erdos1162.RegularOuterCarry.normalSpace_reindexBlocks_eq_affinePairSumPointSpace_of_pair_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalSpace_reindexBlocks_eq_affinePairSumPointSpace_of_pair_layers

/-- info: 'Erdos1162.RegularOuterCarry.normalSpace_relativeDenominator_eq_constantPairSumPointSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalSpace_relativeDenominator_eq_constantPairSumPointSpace

end Erdos1162.RegularOuterCarry

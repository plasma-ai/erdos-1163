module

public import Erdos1162.BinaryExtraspecialCarryWords
public import Erdos1162.BinaryExtraspecialHeadTwoMasks
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.LinearAlgebra.Pi

/-!
# Certificate that extraspecial square carries lie in the augmentation

Expresses mask membership on decoded eight-point vectors (`carryMaskMem`) and records, for each
head-two mask row, kernel rows, augmentation rows and witness combinations checked by computation.
`carry_squares_mem_augmentation_of_constraints` concludes that when the square carries lie in the
module of a head-two row and the relator carries lie in its augmentation, the square carries also
lie in the augmentation.
-/

public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

/-- Membership in the space given by a mask, expressed on decoded vectors. -/
def carryMaskMem (m : BitVec 256) (v : Fin 8 → ZMod 2) : Prop :=
  ∃ a : BitVec 8, vector a = v ∧ inMask m a = true

theorem carryMaskMem_iff {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    {m : BitVec 256} {v : Fin 8 → ZMod 2}
    (hM : ∀ a, vector a ∈ M ↔ inMask m a = true) :
    carryMaskMem m v ↔ v ∈ M := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  constructor
  · rintro ⟨b,he,hb⟩
    rw [← he]
    exact (hM b).mpr hb
  · intro ha
    exact ⟨a,rfl,(hM a).mp ha⟩

private abbrev Vector := Fin 8 → ZMod 2
private abbrev Offsets := Fin 4 → Vector
private abbrev Constraint := Offsets →ₗ[ZMod 2] ZMod 2

private def maskRow (i : Fin 3) : BitVec 256 × BitVec 256 :=
  headTwoMasks[i.val]'(by exact i.isLt)

private def kernelRows (i : Fin 3) : List (BitVec 8) :=
  ![[3,149,85,48,12], [15,204,60], [255]] i

private def augmentationRows (i : Fin 3) : List (BitVec 8) :=
  ![[3,129,65,33,17,9,5], [3,149,85,48,12], [15,204,60]] i

private def witnesses (i : Fin 3) : List (BitVec 97) :=
  ![
    [64721959373253498468950867968, 39614081257132168796771975168,
      39963158587545892970968383488, 39614081257132168796771975168,
      39963158587545892970968383488, 0, 64721959373253498468950867968,
      30078981086376684838570688512, 9903520314283042199192993792,
      114258903757782543531711135744, 0, 30078981086376684838570688512,
      9903520314283042199192993792, 114258903757782543531711135744, 0, 0, 0,
      104299470774798581084381511680, 104299470774798581084381511680,
      104357499214140083284767408128, 104357499214140083284767408128, 0,
      104357499359408192865230127104, 104357499359408192865230127104, 0, 0,
      104357499211834240275553714176, 104357499211834240275553714176],
    [95170067325593321472, 92233720368547758080, 95170067325593321472, 2936346957045563392,
      95170067325593321472, 40118065480616378368, 55340232221128654848, 40118065480616378368,
      40118065480616378368, 21671321406906826752, 0, 864691128455135232, 864691128455135232, 0,
      0, 0, 70368744177664, 70368744177664, 0, 0],
    [0, 103079215104, 103079215104, 34359738368, 0, 34359738368, 0, 0, 0, 0, 0, 0]] i

private def rowFunctional (r : BitVec 8) : Vector →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ j, vector r j * v j
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a b := by simp [smul_eq_mul,Finset.mul_sum,mul_left_comm]

private def annihilatedBy (rows : List (BitVec 8)) (v : Vector) : Bool :=
  rows.all fun r => decide (rowFunctional r v = 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem annihilator_masks_checked : ∀ i : Fin 3, ∀ a : Fin 256,
    let v := BitVec.ofFin a
    (inMask (maskRow i).1 v = annihilatedBy (kernelRows i) (vector v)) ∧
      (inMask (maskRow i).2 v = annihilatedBy (augmentationRows i) (vector v)) := by
  decide +kernel

private theorem carryMaskMem_iff_annihilatedBy {m : BitVec 256} (rows : List (BitVec 8))
    (hm : ∀ a, inMask m a = annihilatedBy rows (vector a)) (v : Vector) :
    carryMaskMem m v ↔ ∀ r ∈ rows, rowFunctional r v = 0 := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  have hs : carryMaskMem m (vector a) ↔ inMask m a = true := by
    constructor
    · rintro ⟨b,hb,hh⟩
      exact (vector_injective hb) ▸ hh
    · intro ha
      exact ⟨a,rfl,ha⟩
  rw [hs,hm]
  simp [annihilatedBy,List.all_eq_true]

private def squareConstraint (j : Fin 4) (r : BitVec 8) : Constraint :=
  (rowFunctional r).comp (carryOffsets (squareLetters j))

private def relatorConstraint (j : Fin 11) (r : BitVec 8) : Constraint :=
  (rowFunctional r).comp (carryOffsets (carryRelator j))

private def inputs (i : Fin 3) : List Constraint :=
  ((List.finRange 4).flatMap fun j => (kernelRows i).map (squareConstraint j)) ++
    (List.finRange 11).flatMap fun j => (augmentationRows i).map (relatorConstraint j)

private def terms (i : Fin 3) (mask : BitVec 97) : List Constraint :=
  (inputs i).zipIdx.filterMap fun (f,n) => if mask.getLsbD n then some f else none

private theorem terms_subset_inputs (i : Fin 3) (mask : BitVec 97) {f : Constraint}
    (hf : f ∈ terms i mask) : f ∈ inputs i := by
  obtain ⟨⟨g,n⟩,hg,hf⟩ := List.mem_filterMap.mp hf
  cases h : mask.getLsbD n
  · simp [h] at hf
  · have he : g = f := by simpa [h] using hf
    obtain ⟨hn,hg'⟩ := List.mem_zipIdx' hg
    rw [← he,hg']
    exact List.getElem_mem hn

private def offsetBasis (i : Fin 4) (j : Fin 8) : Offsets := Pi.single i (Pi.single j 1)

private def targetSum (i : Fin 3) (j : Fin 4) (k : Fin (augmentationRows i).length) : Constraint :=
  (terms i ((witnesses i)[j.val * (augmentationRows i).length + k.val]?.getD 0)).sum

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem constraints_checked : ∀ (i : Fin 3) (j : Fin 4)
    (k : Fin (augmentationRows i).length) (u : Fin 4) (v : Fin 8),
    squareConstraint j ((augmentationRows i).get k) (offsetBasis u v) =
      targetSum i j k (offsetBasis u v) := by
  decide +kernel

private theorem constraint_eq_of_basis {f g : Constraint}
    (h : ∀ i j, f (offsetBasis i j) = g (offsetBasis i j)) : f = g := by
  apply LinearMap.ext
  intro x
  have he : x = ∑ i : Fin 4, ∑ j : Fin 8, x i j • offsetBasis i j := by
    funext i j
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [offsetBasis]
      · intro l _ hl
        simp [offsetBasis,Pi.single_eq_of_ne (Ne.symm hl)]
      · simp
    · intro l _ hl
      simp [offsetBasis,Pi.single_eq_of_ne (Ne.symm hl)]
    · simp
  calc
    f x = f (∑ i : Fin 4, ∑ j : Fin 8, x i j • offsetBasis i j) := congrArg f he
    _ = ∑ i : Fin 4, ∑ j : Fin 8, x i j • f (offsetBasis i j) := by
      simp only [map_sum,map_smul]
    _ = ∑ i : Fin 4, ∑ j : Fin 8, x i j • g (offsetBasis i j) := by
      simp only [h]
    _ = g (∑ i : Fin 4, ∑ j : Fin 8, x i j • offsetBasis i j) := by
      simp only [map_sum,map_smul]
    _ = g x := congrArg g he.symm

private theorem targetSum_eq_zero_of_inputs (i : Fin 3) (j : Fin 4)
    (k : Fin (augmentationRows i).length) (x : Offsets)
    (hin : ∀ f ∈ inputs i, f x = 0) : targetSum i j k x = 0 := by
  let L := terms i ((witnesses i)[j.val * (augmentationRows i).length + k.val]?.getD 0)
  have hL : ∀ f ∈ L, f x = 0 := fun f hf => hin f (terms_subset_inputs _ _ hf)
  suffices hs : ∀ l : List Constraint, (∀ f ∈ l, f x = 0) → l.sum x = 0 from hs L hL
  intro l
  induction l with
  | nil => intro _; rfl
  | cons f l ih =>
    intro hl
    rw [List.sum_cons,LinearMap.add_apply,hl f List.mem_cons_self,zero_add]
    exact ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))

/-- The checked linear combinations force each square carry into the augmentation. -/
theorem carry_squares_mem_augmentation_of_constraints
    (row : BitVec 256 × BitVec 256) (hrow : row ∈ headTwoMasks) (x : Fin 4 → Fin 8 → ZMod 2)
    (hsq : ∀ j, carryMaskMem row.1 (carryOffsets (squareLetters j) x))
    (hrel : ∀ j, carryMaskMem row.2 (carryOffsets (carryRelator j) x)) :
    ∀ j, carryMaskMem row.2 (carryOffsets (squareLetters j) x) := by
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hrow
  let i : Fin 3 := ⟨n,hn⟩
  let hK := carryMaskMem_iff_annihilatedBy (kernelRows i) (m := (maskRow i).1)
    (fun a => by simpa using (annihilator_masks_checked i a.toFin).1)
  let hA := carryMaskMem_iff_annihilatedBy (augmentationRows i) (m := (maskRow i).2)
    (fun a => by simpa using (annihilator_masks_checked i a.toFin).2)
  have hin (f : Constraint) (hf : f ∈ inputs i) : f x = 0 := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact (hK _).mp (hsq j) r hr
    · obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact (hA _).mp (hrel j) r hr
  intro j
  apply (hA _).mpr
  intro r hr
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
  have hEq := constraint_eq_of_basis (constraints_checked i j k)
  change squareConstraint j ((augmentationRows i).get k) x = 0
  rw [hEq]
  exact targetSum_eq_zero_of_inputs i j k x hin

/-- info: 'Erdos1162.ExtraspecialBinaryModule.carry_squares_mem_augmentation_of_constraints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms carry_squares_mem_augmentation_of_constraints

end Erdos1162.ExtraspecialBinaryModule

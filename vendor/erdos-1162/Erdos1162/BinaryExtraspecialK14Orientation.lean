module

public import Erdos1162.BinaryExtraspecialCarryCertificate
import Mathlib.LinearAlgebra.Pi

/-!
# Source orientation for the extraspecial K14 kernel

Defines `k14Masks`, the extraspecial kernel of order eight with its augmentation of order two, as
the first head-two mask row. Using checked witness combinations of the square and relator
constraints, `k14_exists_source_orientation` shows that if the square carries lie in the K14 kernel
and the relator carries in its augmentation, one orientation vector `a` moves all four generator
offsets into the K14 kernel.
-/

public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

/-- The literal extraspecial kernel of order eight and its augmentation of order two. -/
@[expose]
def k14Masks : BitVec 256 × BitVec 256 := headTwoMasks[0]'(by decide)

theorem k14Masks_eq_headTwoMasks_zero : k14Masks = headTwoMasks[0]'(by decide) := rfl

private abbrev Vector := Fin 8 → ZMod 2
private abbrev Offsets := Fin 4 → Vector
private abbrev Constraint := Offsets →ₗ[ZMod 2] ZMod 2

private def kernelRows : List (BitVec 8) := [3,149,85,48,12]
private def augmentationRows : List (BitVec 8) := [3,129,65,33,17,9,5]

private def rowFunctional (r : BitVec 8) : Vector →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ j, vector r j * v j
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a b := by simp [smul_eq_mul,Finset.mul_sum,mul_left_comm]

private def annihilatedBy (rows : List (BitVec 8)) (v : Vector) : Bool :=
  rows.all fun r => decide (rowFunctional r v = 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem masks_checked : ∀ a : Fin 256,
    let v := BitVec.ofFin a
    (inMask k14Masks.1 v = annihilatedBy kernelRows (vector v)) ∧
      (inMask k14Masks.2 v = annihilatedBy augmentationRows (vector v)) := by
  decide +kernel

private theorem mem_iff_annihilated {m : BitVec 256} (rows : List (BitVec 8))
    (hm : ∀ a, inMask m a = annihilatedBy rows (vector a)) (v : Vector) :
    carryMaskMem m v ↔ ∀ r ∈ rows, rowFunctional r v = 0 := by
  let M : Submodule (ZMod 2) Vector := ⨅ r : {r // r ∈ rows}, (rowFunctional r.val).ker
  have hM (y : Vector) : y ∈ M ↔ ∀ r ∈ rows, rowFunctional r y = 0 := by
    simp [M,Submodule.mem_iInf,LinearMap.mem_ker]
  apply (carryMaskMem_iff (M := M) ?_).trans (hM v)
  intro a
  rw [hM,hm]
  simp [annihilatedBy,List.all_eq_true]

private def squareConstraint (j : Fin 4) (r : BitVec 8) : Constraint :=
  (rowFunctional r).comp (carryOffsets (squareLetters j))

private def relatorConstraint (j : Fin 11) (r : BitVec 8) : Constraint :=
  (rowFunctional r).comp (carryOffsets (carryRelator j))

private def constraints : List Constraint :=
  ((List.finRange 4).flatMap fun j => kernelRows.map (squareConstraint j)) ++
    (List.finRange 11).flatMap fun j => augmentationRows.map (relatorConstraint j)

private def orientationRows : Fin 8 → BitVec 32 := ![0,0,0,3,0,768,0,918]

private def orientation : Offsets →ₗ[ZMod 2] Vector where
  toFun x p := ∑ i : Fin 4, ∑ q : Fin 8,
    (if (orientationRows p).getLsbD (8 * i.val + q.val) then 1 else 0) * x i q
  map_add' a b := by
    funext p
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' a b := by
    funext p
    simp [smul_eq_mul,Finset.mul_sum,mul_left_comm]

private def correction (i : Fin 4) : Offsets →ₗ[ZMod 2] Vector :=
  LinearMap.proj i + (LinearMap.funLeft (ZMod 2) (ZMod 2)
    (TreeSylowEight.bitAction (carryGenerator i))).comp orientation - orientation

private def witnesses : Fin 20 → BitVec 97 := ![
  0, 0, 24758800785707605497982484480, 25107878116121329672178892800,
  64721959373253498468950867968, 0, 49536944384529045062760267776,
  84179922671405858693140447232, 30078981086376684838570688512, 69673719530395019568547364864,
  59842273675085674694311936, 54798189551491911231081545728, 55128831208760673840910041088,
  104299470774798581084381511680, 104357499214140083284767408128, 371745132829816992554811392,
  69675835593301202938632339456, 133716867204085317097880551424, 576460752303423488,
  104357499211834240275553714176]

private def terms (mask : BitVec 97) : List Constraint :=
  constraints.zipIdx.filterMap fun (f,n) => if mask.getLsbD n then some f else none

private theorem terms_subset_constraints (mask : BitVec 97) {f : Constraint}
    (hf : f ∈ terms mask) : f ∈ constraints := by
  obtain ⟨⟨g,n⟩,hg,hf⟩ := List.mem_filterMap.mp hf
  cases h : mask.getLsbD n
  · simp [h] at hf
  · have he : g = f := by simpa [h] using hf
    obtain ⟨hn,hg'⟩ := List.mem_zipIdx' hg
    rw [← he,hg']
    exact List.getElem_mem hn

private def witnessSum (i : Fin 4) (j : Fin 5) : Constraint :=
  (terms (witnesses ⟨5 * i.val + j.val,by omega⟩)).sum

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witnesses_checked : ∀ (i : Fin 4) (j : Fin 5) (u : Fin 4) (v : Fin 8),
    (rowFunctional (kernelRows.get j)).comp (correction i) (Pi.single u (Pi.single v 1)) =
      witnessSum i j (Pi.single u (Pi.single v 1)) := by
  decide +kernel

private theorem constraint_eq_of_basis {f g : Constraint}
    (h : ∀ (i : Fin 4) (j : Fin 8), f (Pi.single i (Pi.single j 1)) = g (Pi.single i (Pi.single j 1))) :
    f = g := by
  apply LinearMap.pi_ext'
  intro i
  apply LinearMap.pi_ext
  intro j c
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel
  rcases h01 c with rfl | rfl
  · simp
  · exact h i j

private theorem sum_eq_zero (x : Offsets) (l : List Constraint) (h : ∀ f ∈ l, f x = 0) :
    l.sum x = 0 := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.sum_cons,LinearMap.add_apply,h f List.mem_cons_self,zero_add]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- One orientation removes all four generator offsets modulo the literal extraspecial K14
kernel, provided the square and derived-relator offsets satisfy their respective constraints. -/
theorem k14_exists_source_orientation (x : Fin 4 → Fin 8 → ZMod 2)
    (hsq : ∀ j, carryMaskMem k14Masks.1 (carryOffsets (squareLetters j) x))
    (hrel : ∀ j, carryMaskMem k14Masks.2 (carryOffsets (carryRelator j) x)) :
    ∃ a : Fin 8 → ZMod 2, ∀ i, carryMaskMem k14Masks.1
      (x i + (fun j => a (TreeSylowEight.bitAction (carryGenerator i) j)) - a) := by
  let hK := mem_iff_annihilated kernelRows (m := k14Masks.1)
    (fun a => by simpa using (masks_checked a.toFin).1)
  let hA := mem_iff_annihilated augmentationRows (m := k14Masks.2)
    (fun a => by simpa using (masks_checked a.toFin).2)
  have hc (f : Constraint) (hf : f ∈ constraints) : f x = 0 := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact (hK _).mp (hsq j) r hr
    · obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact (hA _).mp (hrel j) r hr
  refine ⟨orientation x,fun i => (hK _).mpr ?_⟩
  intro r hr
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  change (rowFunctional (kernelRows.get j)).comp (correction i) x = 0
  rw [constraint_eq_of_basis (witnesses_checked i j)]
  exact sum_eq_zero x _ (fun f hf => hc f (terms_subset_constraints _ hf))

/-- info: 'Erdos1162.ExtraspecialBinaryModule.k14_exists_source_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms k14_exists_source_orientation

end Erdos1162.ExtraspecialBinaryModule

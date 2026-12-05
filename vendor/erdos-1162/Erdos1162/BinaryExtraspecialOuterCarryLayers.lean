module

public import Erdos1162.BinaryExtraspecialOuterCarryCertificate
public import Erdos1162.BinaryExtraspecialK14Orientation
public import Erdos1162.BinaryPairCanonicalLabels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Zero and sum layers of the extraspecial outer carry

Splits a vector on the sixteen points of eight binary pairs into its zero layer (`zeroLayer`) and
its layer of pair sums (`sumLayer`), and rewrites the checked annihilator rows in these layers. The
phi-zero state is an even zero layer with sum layer in the literal K14 module
(`pointState_iff_zeroLayer_sumLayer`), and its augmentation is a zero layer orthogonal to K14
(`orthogonalK14`) with sum layer in the augmentation of K14 (`pointRadical_iff_zeroLayer_sumLayer`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialOuterCarry

open ExtraspecialBinaryModule

/-- The values on the zero points of the physical binary pairs. -/
def zeroLayer (v : Vector) (i : Fin 8) : ZMod 2 := v (eightPairPointIndex (i,0))

/-- The sums of the two values on each physical binary pair. -/
def sumLayer (v : Vector) (i : Fin 8) : ZMod 2 :=
  v (eightPairPointIndex (i,0)) + v (eightPairPointIndex (i,1))

private theorem index_zero : ∀ i : Fin 8, eightPairPointIndex (i,0) = i.castAdd 8 := by
  decide +kernel

private theorem index_one : ∀ i : Fin 8, eightPairPointIndex (i,1) = i.natAdd 8 := by
  decide +kernel

private def layerRow (r : BitVec 8) (v : Fin 8 → ZMod 2) : ZMod 2 :=
  ∑ i, scalar (r.getLsbD i.val) * v i

private theorem rowValue_zeroLayer (m : BitVec 16) (r : BitVec 8) (v : Vector)
    (hlo : ∀ i : Fin 8, m.getLsbD i.val = r.getLsbD i.val)
    (hhi : ∀ i : Fin 8, m.getLsbD (8+i.val) = false) :
    rowValue m v = layerRow r (zeroLayer v) := by
  unfold rowValue layerRow zeroLayer
  rw [Fin.sum_univ_add (a := 8) (b := 8)]
  change (∑ i : Fin 8, scalar (m.getLsbD i.val) * v (i.castAdd 8)) +
    (∑ i : Fin 8, scalar (m.getLsbD (8+i.val)) * v (i.natAdd 8)) = _
  simp [hlo,hhi,index_zero,scalar]

private theorem rowValue_sumLayer (m : BitVec 16) (r : BitVec 8) (v : Vector)
    (hlo : ∀ i : Fin 8, m.getLsbD i.val = r.getLsbD i.val)
    (hhi : ∀ i : Fin 8, m.getLsbD (8+i.val) = r.getLsbD i.val) :
    rowValue m v = layerRow r (sumLayer v) := by
  unfold rowValue layerRow sumLayer
  rw [Fin.sum_univ_add (a := 8) (b := 8)]
  change (∑ i : Fin 8, scalar (m.getLsbD i.val) * v (i.castAdd 8)) +
    (∑ i : Fin 8, scalar (m.getLsbD (8+i.val)) * v (i.natAdd 8)) = _
  simp only [hlo,hhi,index_zero,index_one,mul_add,Finset.sum_add_distrib]

private def stateSumRows : Fin 5 → BitVec 8 := ![3,166,170,48,192]
private def radicalZeroRows : Fin 3 → BitVec 8 := ![195,204,240]
private def radicalSumRows : Fin 7 → BitVec 8 := ![3,6,10,18,34,66,130]

private theorem stateRow_zero (v : Vector) : rowValue (stateRows 0) v = ∑ i, zeroLayer v i := by
  have hlo : ∀ i : Fin 8, (stateRows 0).getLsbD i.val = (255#8).getLsbD i.val := by decide +kernel
  have hhi : ∀ i : Fin 8, (stateRows 0).getLsbD (8+i.val) = false := by decide +kernel
  have hfull : ∀ i : Fin 8, (255#8).getLsbD i.val = true := by decide +kernel
  rw [rowValue_zeroLayer _ _ v hlo hhi]
  simp only [layerRow,hfull,scalar,ite_true,one_mul]

private theorem stateRow_sum (v : Vector) (i : Fin 5) :
    rowValue (stateRows i.succ) v = layerRow (stateSumRows i) (sumLayer v) := by
  have hlo : ∀ (i : Fin 5) (q : Fin 8),
      (stateRows i.succ).getLsbD q.val = (stateSumRows i).getLsbD q.val := by decide +kernel
  have hhi : ∀ (i : Fin 5) (q : Fin 8),
      (stateRows i.succ).getLsbD (8+q.val) = (stateSumRows i).getLsbD q.val := by decide +kernel
  exact rowValue_sumLayer _ _ v (hlo i) (hhi i)

private theorem radicalRow_zero (v : Vector) (i : Fin 3) :
    rowValue (radicalRows (i.castAdd 7)) v = layerRow (radicalZeroRows i) (zeroLayer v) := by
  have hlo : ∀ (i : Fin 3) (q : Fin 8),
      (radicalRows (i.castAdd 7)).getLsbD q.val = (radicalZeroRows i).getLsbD q.val := by decide +kernel
  have hhi : ∀ (i : Fin 3) (q : Fin 8),
      (radicalRows (i.castAdd 7)).getLsbD (8+q.val) = false := by decide +kernel
  exact rowValue_zeroLayer _ _ v (hlo i) (hhi i)

private theorem radicalRow_sum (v : Vector) (i : Fin 7) :
    rowValue (radicalRows (i.natAdd 3)) v = layerRow (radicalSumRows i) (sumLayer v) := by
  have hlo : ∀ (i : Fin 7) (q : Fin 8),
      (radicalRows (i.natAdd 3)).getLsbD q.val = (radicalSumRows i).getLsbD q.val := by decide +kernel
  have hhi : ∀ (i : Fin 7) (q : Fin 8),
      (radicalRows (i.natAdd 3)).getLsbD (8+q.val) = (radicalSumRows i).getLsbD q.val := by decide +kernel
  exact rowValue_sumLayer _ _ v (hlo i) (hhi i)

private def layerFunctional (r : BitVec 8) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := layerRow r
  map_add' a b := by simp [layerRow,mul_add,Finset.sum_add_distrib]
  map_smul' a b := by simp [layerRow,smul_eq_mul,Finset.mul_sum,mul_left_comm]

private theorem maskMem_iff_layerRows {n : ℕ} (rows : Fin n → BitVec 8) (m : BitVec 256)
    (h : ∀ a : Fin 256, (∀ i, layerRow (rows i) (vector (BitVec.ofFin a)) = 0) ↔
      inMask m (BitVec.ofFin a) = true) (v : Fin 8 → ZMod 2) :
    carryMaskMem m v ↔ ∀ i, layerRow (rows i) v = 0 := by
  let M : Submodule (ZMod 2) (Fin 8 → ZMod 2) := ⨅ i, (layerFunctional (rows i)).ker
  have hM (y : Fin 8 → ZMod 2) : y ∈ M ↔ ∀ i, layerRow (rows i) y = 0 := by
    simp [M,Submodule.mem_iInf,LinearMap.mem_ker,layerFunctional]
  apply (carryMaskMem_iff (M := M) ?_).trans (hM v)
  intro a
  rw [hM]
  simpa using h a.toFin

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem state_mask_rows (v : Fin 8 → ZMod 2) :
    carryMaskMem k14Masks.1 v ↔ ∀ i, layerRow (stateSumRows i) v = 0 := by
  apply maskMem_iff_layerRows
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem radical_mask_rows (v : Fin 8 → ZMod 2) :
    carryMaskMem k14Masks.2 v ↔ ∀ i, layerRow (radicalSumRows i) v = 0 := by
  apply maskMem_iff_layerRows
  decide +kernel

/-- In the actual point chart, the phi-zero state is an even zero layer
and a sum layer in the literal K14 module. -/
theorem pointState_iff_zeroLayer_sumLayer (v : Vector) :
    pointState v ↔ (∑ i, zeroLayer v i) = 0 ∧ carryMaskMem k14Masks.1 (sumLayer v) := by
  constructor
  · intro h
    refine ⟨(stateRow_zero v) ▸ h 0,(state_mask_rows _).mpr ?_⟩
    intro i
    exact (stateRow_sum v i) ▸ h i.succ
  · rintro ⟨hzero,hsum⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · rwa [stateRow_zero]
    · rw [stateRow_sum]
      exact (state_mask_rows _).mp hsum j

private def k14Codes : Fin 8 → BitVec 8 := ![0,15,51,60,195,204,240,255]

private theorem k14_codes_checked : ∀ b : Fin 256,
    inMask k14Masks.1 (BitVec.ofFin b) = true ↔ ∃ i, k14Codes i = BitVec.ofFin b := by
  decide +kernel

/-- The zero layer is orthogonal to every vector of the literal K14 module. -/
def orthogonalK14 (v : Fin 8 → ZMod 2) : Prop :=
  ∀ a : BitVec 8, inMask k14Masks.1 a = true → (∑ i, vector a i * v i) = 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem orthogonal_codes : ∀ a : Fin 256,
    (∀ i, layerRow (radicalZeroRows i) (vector (BitVec.ofFin a)) = 0) ↔
    (∀ i, (∑ j, vector (k14Codes i) j * vector (BitVec.ofFin a) j) = 0) := by
  decide +kernel

private theorem orthogonal_iff_radical_rows (v : Fin 8 → ZMod 2) :
    orthogonalK14 v ↔ ∀ i, layerRow (radicalZeroRows i) v = 0 := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  have he := orthogonal_codes a.toFin
  rw [BitVec.ofFin_toFin] at he
  rw [he]
  constructor
  · intro h i
    exact h _ (by
      have hc := (k14_codes_checked (k14Codes i).toFin).mpr
      simpa using hc ⟨i,(BitVec.ofFin_toFin _).symm⟩)
  · intro h b hb
    have hc := k14_codes_checked b.toFin
    rw [BitVec.ofFin_toFin] at hc
    obtain ⟨i,rfl⟩ := hc.mp hb
    exact h i

/-- The augmentation has an orthogonal zero layer and a sum layer in the
augmentation of the literal K14 module. -/
theorem pointRadical_iff_zeroLayer_sumLayer (v : Vector) :
    pointRadical v ↔ orthogonalK14 (zeroLayer v) ∧ carryMaskMem k14Masks.2 (sumLayer v) := by
  constructor
  · intro h
    refine ⟨(orthogonal_iff_radical_rows _).mpr ?_,(radical_mask_rows _).mpr ?_⟩
    · intro i
      exact (radicalRow_zero v i) ▸ h (i.castAdd 7)
    · intro i
      exact (radicalRow_sum v i) ▸ h (i.natAdd 3)
  · rintro ⟨hzero,hsum⟩ i
    by_cases hi : i.val < 3
    · let j : Fin 3 := ⟨i.val,hi⟩
      have hj : j.castAdd 7 = i := Fin.ext rfl
      rw [← hj,radicalRow_zero]
      exact (orthogonal_iff_radical_rows _).mp hzero j
    · let j : Fin 7 := ⟨i.val-3,by omega⟩
      have hj : j.natAdd 3 = i := by
        apply Fin.ext
        change 3 + (i.val-3) = i.val
        omega
      rw [← hj,radicalRow_sum]
      exact (radical_mask_rows _).mp hsum j

/-- info: 'Erdos1162.ExtraspecialOuterCarry.pointState_iff_zeroLayer_sumLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointState_iff_zeroLayer_sumLayer

/-- info: 'Erdos1162.ExtraspecialOuterCarry.pointRadical_iff_zeroLayer_sumLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointRadical_iff_zeroLayer_sumLayer

end Erdos1162.ExtraspecialOuterCarry

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max

/-!
# Face coordinates for the regular sixteen-point binary module

The coordinate map `C` on `BitVec 4 → ZMod 2` indexes faces by decreasing cardinality and sums the
coefficients over all supersets of each face (`C_apply`). These sums determine the vector
(`C_injective`). For a translation difference in direction `i`, the coefficient at a face containing
`i` equals the original coefficient at the face with `i` erased, and all other coefficients vanish
(`C_displacement_unit`).
-/

@[expose] public section

/-! Coordinates for the elementary regular sixteen-point binary module.
The coefficient at a face is the sum of the original coefficients at its
supersets. A coordinate translation difference inserts the corresponding bit. -/

set_option autoImplicit false
open scoped BigOperators

namespace Erdos1162.ElementarySixteenCoordinates

abbrev Vector := BitVec 4 → ZMod 2

local instance : Fintype (BitVec 4) :=
  Fintype.ofEquiv (Fin (2 ^ 4)) BitVec.equivFin.toEquiv.symm

/-- Larger indices have smaller face cardinality. Within a fixed
cardinality the masks are in increasing binary order. -/
def mask (a : Fin 16) : BitVec 4 := ![15, 7, 11, 13, 14, 3, 5, 6, 9, 10, 12, 1, 2, 4, 8, 0] a

def maskIndex (b : BitVec 4) : Fin 16 :=
  ![15, 11, 12, 5, 13, 6, 7, 1, 14, 8, 9, 2, 10, 3, 4, 0] b.toFin

@[simp] theorem maskIndex_mask : ∀ a, maskIndex (mask a) = a := by decide +kernel

private theorem mask_maskIndex_check :
    ∀ b : Fin 16, mask (maskIndex (BitVec.ofFin b)) = BitVec.ofFin b := by decide +kernel

@[simp] theorem mask_maskIndex (b : BitVec 4) : mask (maskIndex b) = b :=
  mask_maskIndex_check b.toFin

def bitSupport (b : BitVec 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => b.getLsbD i.val = true)

def face (a : Fin 16) : Finset (Fin 4) := bitSupport (mask a)

def unitBit (i : Fin 4) : BitVec 4 := BitVec.ofNat 4 (2 ^ i.val)

def eraseBit (i : Fin 4) (a : Fin 16) : Fin 16 := maskIndex (mask a &&& ~~~unitBit i)

def insertBit (i : Fin 4) (a : Fin 16) : Fin 16 := maskIndex (mask a ||| unitBit i)

theorem face_eraseBit : ∀ (i : Fin 4) (a : Fin 16),
    face (eraseBit i a) = (face a).erase i := by decide +kernel

private theorem lt_of_face_ssubset : ∀ (a b : Fin 16), face a ⊆ face b → a ≠ b → b < a := by
  decide +kernel

/-- The translation by `g` minus the identity in characteristic two. -/
def displacement (g : BitVec 4) : Vector →ₗ[ZMod 2] Vector where
  toFun v x := v (g ^^^ x) + v x
  map_add' v w := by
    funext x
    exact add_add_add_comm (v (g ^^^ x)) (w (g ^^^ x)) (v x) (w x)
  map_smul' r v := by
    funext x
    exact (mul_add r (v (g ^^^ x)) (v x)).symm

@[simp] theorem displacement_apply (g : BitVec 4) (v : Vector) (x : BitVec 4) :
    displacement g v x = v (g ^^^ x) + v x := rfl

/-- The indicator of the upper interval at the specified face. -/
def rowWeight (a : Fin 16) (x : BitVec 4) : ZMod 2 :=
  if face a ⊆ bitSupport x then 1 else 0

/-- Squarefree coefficients in the ordered face basis. -/
def C : Vector →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun v a := ∑ x : BitVec 4, rowWeight a x * v x
  map_add' v w := by
    funext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact mul_left_comm ..

theorem C_apply (v : Vector) (a : Fin 16) :
    C v a = ∑ x : BitVec 4, if face a ⊆ bitSupport x then v x else 0 := by
  change (∑ x : BitVec 4, rowWeight a x * v x) = _
  apply Finset.sum_congr rfl
  intro x _
  simp only [rowWeight, ite_mul, zero_mul, one_mul]

theorem C_injective : Function.Injective C := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  classical
  by_contra hn
  let active := Finset.univ.filter (fun a : Fin 16 => v (mask a) ≠ 0)
  have hactive : active.Nonempty := by
    have hex : ∃ x : BitVec 4, v x ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨x, hx⟩ := hex
    exact ⟨maskIndex x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩
  let a := active.min' hactive
  have ha : v (mask a) ≠ 0 := (Finset.mem_filter.mp (active.min'_mem hactive)).2
  have hsum : C v a = v (mask a) := by
    rw [C_apply]
    calc
      _ = (if face a ⊆ bitSupport (mask a) then v (mask a) else 0) := by
        apply Fintype.sum_eq_single (mask a)
        intro x hx
        by_cases hs : face a ⊆ bitSupport x
        · simp only [ite_eq_left hs]
          by_contra hnonzero
          have hb : maskIndex x ∈ active :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hnonzero⟩
          have hle : a ≤ maskIndex x := active.min'_le (maskIndex x) hb
          have hne : a ≠ maskIndex x := by
            intro h
            apply hx
            simpa using (congrArg mask h).symm
          have hlt := lt_of_face_ssubset a (maskIndex x) (by simpa [face] using hs) hne
          exact (not_lt_of_ge hle) hlt
        · simp only [ite_eq_right hs]
      _ = v (mask a) := by simp [face]
  exact ha (hsum.symm.trans (congrFun hv a))

private theorem rowDisplacement_check : ∀ (i : Fin 4) (a b : Fin 16),
    rowWeight a (unitBit i ^^^ BitVec.ofFin b) + rowWeight a (BitVec.ofFin b) =
      if i ∈ face a then rowWeight (eraseBit i a) (BitVec.ofFin b) else 0 := by
  decide +kernel

private theorem rowDisplacement (i : Fin 4) (a : Fin 16) (x : BitVec 4) :
    rowWeight a (unitBit i ^^^ x) + rowWeight a x =
      if i ∈ face a then rowWeight (eraseBit i a) x else 0 :=
  rowDisplacement_check i a x.toFin

/-- A coordinate of a translated difference comes from erasing its
translation bit, with zero when that bit is absent. -/
theorem C_displacement_unit (i : Fin 4) (v : Vector) (a : Fin 16) :
    C (displacement (unitBit i) v) a = if i ∈ face a then C v (eraseBit i a) else 0 := by
  let e : BitVec 4 ≃ BitVec 4 :=
    Function.Involutive.toPerm (fun x => unitBit i ^^^ x) (by
      intro x
      simp [← BitVec.xor_assoc])
  have hsum : (∑ x : BitVec 4, rowWeight a x * v (unitBit i ^^^ x)) =
      ∑ x : BitVec 4, rowWeight a (unitBit i ^^^ x) * v x := by
    apply (Fintype.sum_equiv e _ _ _)
    intro x
    change rowWeight a x * v (unitBit i ^^^ x) =
      rowWeight a (unitBit i ^^^ (unitBit i ^^^ x)) * v (unitBit i ^^^ x)
    simp [← BitVec.xor_assoc]
  change (∑ x : BitVec 4, rowWeight a x * displacement (unitBit i) v x) = _
  simp only [displacement_apply, mul_add, Finset.sum_add_distrib, hsum]
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, rowDisplacement]
  by_cases h : i ∈ face a <;> simp [C, h]

end Erdos1162.ElementarySixteenCoordinates

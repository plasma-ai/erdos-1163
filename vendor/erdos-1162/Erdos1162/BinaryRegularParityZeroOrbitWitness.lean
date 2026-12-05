module

public import Erdos1162.BinaryEightPairCoordinates
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orbit witnesses outside the regular parity-zero state

Defines, on the sixteen pair coordinates over `𝔽₂`, the parity-zero state `state` and the
four-dimensional relative radical `radical` as kernels of explicit projections, and seven test
operators `act r` built from a pair permutation and a displacement vector. Each operator moves state
vectors by elements of the radical (`displacement_mem_radical`). `exists_three_rows` shows, from a
kernel-checked table of row choices, that every vector outside the state has three operator images
in distinct cosets of the radical.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Erdos1162.BinaryRegularParityZeroOrbitWitness

open Equiv
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def decode {n : ℕ} (w : BitVec n) (i : Fin n) : ZMod 2 :=
  (w.getLsbD i.val).toNat

def projectionOf {q : ℕ} (m : Fin q → Finset (Fin 16)) :
    BinaryPairRows →ₗ[ZMod 2] (Fin q → ZMod 2) where
  toFun v i := ∑ j ∈ m i, v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

def projection : BinaryPairRows →ₗ[ZMod 2] BinaryEightRows :=
  projectionOf ![{0,1,2,3,4,5,6,7},{8,15},{9,15},{10,15},{11,15},{12,15},{13,15},{14,15}]

def radicalProjection : BinaryPairRows →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
  projectionOf ![{0,5,6,7},{1,4,6,7},{2,4,5,7},{3,4,5,6},
    {8},{9},{10},{11},{12},{13},{14},{15}]

/-- The parity-zero state in the original zero and pair-sum layers. -/
def state : Submodule (ZMod 2) BinaryPairRows := projection.ker

/-- The four-dimensional relative radical in the same original layers. -/
def radical : Submodule (ZMod 2) BinaryPairRows := radicalProjection.ker

def sectionMap : BinaryEightRows →ₗ[ZMod 2] BinaryPairRows where
  toFun v := Fin.append (fun j : Fin 8 => if j = 0 then v 0 else 0)
    (fun j : Fin 8 => if h : j.val < 7 then v ⟨j.val + 1, by omega⟩ else 0)
  map_add' v w := by
    funext b
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.add_apply]
      split <;> simp
    · simp only [Fin.append_right, Pi.add_apply]
      split <;> simp
  map_smul' c v := by
    funext b
    refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
      split <;> simp
    · simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]
      split <;> simp

/-- The pair permutations `σ_r` of the seven test operators, as tables of values. The first five
are the identity. The last two are the two largest nontrivial permutations `σ` of `Fin 8`, in the
lexicographic order of their tables, for which `h ∘ σ + h` is constant for every `h` in the
subspace cut out by the four lower rows of `radicalProjection`. -/
def pairPermTable : Fin 7 → Fin 8 → Fin 8 := ![
  ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4, 5, 6, 7],
  ![0, 1, 2, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4, 5, 6, 7],
  ![7, 2, 1, 4, 3, 6, 5, 0], ![6, 3, 4, 1, 2, 7, 0, 5]]

/-- The displacement vectors `a_r` of the seven test operators, coded by their binary digits. The
first and the last two are zero. The middle four form the basis of the subspace cut out by the
four lower rows of `radicalProjection` chosen greedily from the largest code down. -/
def offsetCodes : Fin 7 → BitVec 8 := ![0, 255, 225, 210, 180, 0, 0]

theorem pairPermTable_involution : ∀ i j, pairPermTable i (pairPermTable i j) = j := by
  decide +kernel

def top (i : Fin 7) : Perm (Fin 8) where
  toFun := pairPermTable i
  invFun := pairPermTable i
  left_inv := pairPermTable_involution i
  right_inv := pairPermTable_involution i

def offset (i : Fin 7) : BinaryEightRows := decode (offsetCodes i)

def act (i : Fin 7) : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  binaryPairAffineRow (top i) (offset i)

private theorem projection_section_basis : ∀ j : Fin 8,
    projection (sectionMap (Pi.single j 1)) = Pi.single j 1 := by
  decide +kernel

private theorem ext_one_basis {n k : ℕ}
    (f g : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (h : ∀ j, f (Pi.single j 1) = g (Pi.single j 1)) : f = g := by
  apply LinearMap.pi_ext
  intro j b
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
  · simp
  · exact h j

set_option maxHeartbeats 2000000 in
theorem projection_section (c : BinaryEightRows) : projection (sectionMap c) = c := by
  have h := ext_one_basis (projection.comp sectionMap) LinearMap.id projection_section_basis
  exact congrArg (fun f : BinaryEightRows →ₗ[ZMod 2] BinaryEightRows => f c) h

private def remainder : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  LinearMap.id - sectionMap.comp projection

theorem remainder_mem_state (v : BinaryPairRows) : v - sectionMap (projection v) ∈ state := by
  change projection (v - sectionMap (projection v)) = 0
  rw [map_sub, projection_section, sub_self]

private def displacement (i : Fin 7) : BinaryPairRows →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
  radicalProjection.comp (((act i) - LinearMap.id).comp remainder)

set_option maxHeartbeats 10000000 in
private theorem displacement_basis : ∀ i : Fin 7, ∀ j : Fin 16,
    displacement i (Pi.single j 1) = 0 := by
  intro i
  fin_cases i <;> decide +kernel

theorem displacement_mem_radical (i : Fin 7) {v : BinaryPairRows} (hv : v ∈ state) :
    act i v - v ∈ radical := by
  change projection v = 0 at hv
  have he := ext_one_basis (displacement i) 0 (displacement_basis i)
  have hz := congrArg (fun f : BinaryPairRows →ₗ[ZMod 2] (Fin 12 → ZMod 2) => f v) he
  change radicalProjection (act i (v - sectionMap (projection v)) -
    (v - sectionMap (projection v))) = 0 at hz
  rw [hv, map_zero, sub_zero] at hz
  exact hz

/-- The first witness row is always the identity. The two other rows depend
only on the upper seven quotient bits for nonzero quotient words. -/
def selectedPairs : Fin 128 → Fin 7 × Fin 7 := ![
  (5, 6), (1, 5), (1, 5), (1, 2), (1, 5), (1, 2), (1, 3), (1, 2),
  (1, 5), (1, 2), (1, 3), (1, 2), (1, 4), (1, 2), (1, 3), (1, 2),
  (1, 5), (1, 2), (1, 4), (1, 2), (1, 3), (1, 2), (1, 3), (1, 2),
  (1, 3), (1, 2), (1, 3), (1, 2), (1, 3), (1, 2), (3, 4), (1, 3),
  (1, 5), (1, 4), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 4), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (2, 4), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 3), (1, 4),
  (1, 5), (1, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (2, 3), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 3), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 3), (1, 3),
  (1, 3), (1, 3), (1, 2), (1, 2), (1, 2), (1, 2), (2, 3), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (2, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 3), (1, 5)
]

def selectedRows (c : BitVec 8) : Fin 3 → Fin 7 :=
  let p := selectedPairs ⟨c.toNat / 2, by have := c.isLt; omega⟩
  ![0,p.1,p.2]

def separated (c : BitVec 8) : Prop :=
  ∀ i j : Fin 3, i ≠ j →
    radicalProjection (act (selectedRows c i) (sectionMap (decode c)) -
      act (selectedRows c j) (sectionMap (decode c))) ≠ 0

instance (c : BitVec 8) : Decidable (separated c) := by unfold separated; infer_instance

set_option maxHeartbeats 100000000 in
private theorem selectedRows_checked : ∀ c : Fin 256, c ≠ 0 → separated (BitVec.ofFin c) := by
  decide +kernel

private theorem quotient_decode (c : BinaryEightRows) :
    ∃ w : Fin 256, decode (BitVec.ofFin w) = c := by
  let a : Fin 8 → Bool := fun i => decide (c i = 1)
  let w : BitVec 8 := (BitVec.ofBoolListLE (List.ofFn a)).cast (by simp)
  refine ⟨w.toFin, funext fun i => ?_⟩
  change (w.getLsbD i.val).toNat = c i
  simp only [w, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_eq_left, Option.getD_some, a]
  exact (show ∀ x : ZMod 2, (decide (x = 1)).toNat = x by decide +kernel) (c i)

/-- Each vector outside the parity-zero state has three literal original
orbit values in distinct cosets modulo its radical. -/
theorem exists_three_rows (v : BinaryPairRows) (hv : v ∉ state) :
    ∃ r : Fin 3 → Fin 7, ∀ i j : Fin 3, i ≠ j → act (r i) v + act (r j) v ∉ radical := by
  obtain ⟨c,hc⟩ := quotient_decode (projection v)
  have hc0 : c ≠ 0 := by
    intro h
    subst c
    apply hv
    change projection v = 0
    rw [← hc]
    decide +kernel
  let w := sectionMap (projection v)
  let z := v - w
  have hz : z ∈ state := remainder_mem_state v
  have hdecomp : v = z + w := (sub_add_cancel v w).symm
  have hs := selectedRows_checked c hc0
  refine ⟨selectedRows (BitVec.ofFin c), ?_⟩
  intro i j hij
  have hsep := hs i j hij
  rw [hc] at hsep
  let r := selectedRows (BitVec.ofFin c)
  have hi := displacement_mem_radical (r i) hz
  have hj := displacement_mem_radical (r j) hz
  have hdiff : act (r i) z - act (r j) z ∈ radical := by
    convert radical.sub_mem hi hj using 1
    abel
  have hchar (a b : BinaryPairRows) : a + b = a - b := by
    funext k
    exact (CharTwo.sub_eq_add (a k) (b k)).symm
  intro hm
  rw [hchar, hdecomp, map_add, map_add] at hm
  have hmove : act (r i) w - act (r j) w ∈ radical := by
    convert radical.sub_mem hm hdiff using 1
    abel
  exact hsep hmove

end Erdos1162.BinaryRegularParityZeroOrbitWitness

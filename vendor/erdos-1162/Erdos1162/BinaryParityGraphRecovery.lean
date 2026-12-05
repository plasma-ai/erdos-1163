module

public import Erdos1162.BinaryEightPairCoordinates
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Choose

/-!
# Recovery of parity graphs from pair layers

Defines the parity of the lower eight entries (`parity`) and the graph matrix whose columns lift a
sum basis with parity bits `phi` and span the parity constant layer (`columns`, `matrix`). For inner
pair coordinates on eight blocks, a row space whose sum layer is spanned by the sum basis and whose
constant layer is the parity kernel is the range of `matrix sumBasis phi` for some `phi`
(`exists_pairCoordinates_eq_parityGraph`); in the zero graph, membership reduces to even lower
parity and the sum layer (`mem_of_zero_parityGraph`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Erdos1162.BinaryParityGraph

/-- Parity of the lower eight entries in the pair coordinate row. -/
def parity : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun q := ∑ i, q i
  map_add' q r := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c q := by simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

private theorem parity_single (i : Fin 8) (c : ZMod 2) :
    parity (Pi.single i c) = c := by
  change (∑ j, Pi.single i c j) = c
  simp

/-- Two nonzero coordinates, in the order of the seven literal parity columns. -/
def parityColumn (j : Fin 7) : Fin 8 → ZMod 2 :=
  Pi.single 0 1 + Pi.single j.rev.succ 1

private theorem parityColumn_mem (j : Fin 7) : parityColumn j ∈ parity.ker := by
  apply LinearMap.mem_ker.mpr
  rw [parityColumn, map_add, parity_single, parity_single]
  decide

private theorem span_parityColumns :
    Submodule.span (ZMod 2) (Set.range parityColumn) = parity.ker := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact parityColumn_mem j
  · intro q hq
    have hz := LinearMap.mem_ker.mp hq
    change (∑ i, q i) = 0 at hz
    rw [Fin.sum_univ_succ] at hz
    have hfirst : (∑ j : Fin 7, q j.succ) = q 0 :=
      (show ∀ a b : ZMod 2, a + b = 0 → b = a by decide) _ _ hz
    have hdecomp : (∑ j : Fin 7, q j.succ • parityColumn j.rev) = q := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [parityColumn, Finset.sum_apply, Pi.single_apply] using hfirst
      · rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [parityColumn]
        · intro k _ hk
          have hne : j.succ ≠ k.succ := fun he => hk (Fin.succ_inj.mp he).symm
          simp [parityColumn, hne]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
    rw [← hdecomp]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.rev, rfl⟩)

/-- The first columns lift the sum basis with a single parity bit. The last
seven columns span the constant layer. -/
def columns {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2) (phi : Fin d → ZMod 2) :
    Fin (d+7) → Fin 16 → ZMod 2 :=
  Fin.addCases (fun j => Fin.append (Pi.single 0 (phi j)) (sumBasis j))
    (fun j => Fin.append (parityColumn j) (0 : Fin 8 → ZMod 2))

/-- The linear map with the given original graph columns. -/
def matrix {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2) (phi : Fin d → ZMod 2) :
    (Fin (d+7) → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) (columns sumBasis phi)

/-- A map given by stored columns agrees with the graph matrix when their
unit columns agree. -/
theorem matrix_eq_of_columns {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2)
    (phi : Fin d → ZMod 2)
    (D : (Fin (d+7) → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2))
    (h : ∀ j, D (Pi.single j 1) = columns sumBasis phi j) : matrix sumBasis phi = D := by
  apply (Pi.basisFun (ZMod 2) (Fin (d+7))).ext
  intro j
  simpa only [Pi.basisFun_apply, matrix, Fintype.linearCombination_apply_single, one_smul]
    using (h j).symm

private def lower : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castAdd 8)

private def upper : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.natAdd 8)

private def includeLower : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun q := Fin.append q (0 : Fin 8 → ZMod 2)
  map_add' q r := by
    let L : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
      LinearMap.pi (Fin.append (LinearMap.proj (R := ZMod 2)) (fun _ : Fin 8 => 0))
    have hL (s : Fin 8 → ZMod 2) : L s = Fin.append s (0 : Fin 8 → ZMod 2) := by
      funext i
      refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
      · simp only [L, LinearMap.pi_apply, Fin.append_left, LinearMap.proj_apply]
      · simp only [L, LinearMap.pi_apply, Fin.append_right, LinearMap.zero_apply, Pi.zero_apply]
    simpa only [hL] using L.map_add q r
  map_smul' c q := by
    let L : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) :=
      LinearMap.pi (Fin.append (LinearMap.proj (R := ZMod 2)) (fun _ : Fin 8 => 0))
    have hL (s : Fin 8 → ZMod 2) : L s = Fin.append s (0 : Fin 8 → ZMod 2) := by
      funext i
      refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
      · simp only [L, LinearMap.pi_apply, Fin.append_left, LinearMap.proj_apply]
      · simp only [L, LinearMap.pi_apply, Fin.append_right, LinearMap.zero_apply, Pi.zero_apply]
    simpa only [hL, RingHom.id_apply] using L.map_smul c q

private theorem eq_append_of_layers {v : Fin 16 → ZMod 2} {q s : Fin 8 → ZMod 2}
    (hq : lower v = q) (hs : upper v = s) : v = Fin.append q s := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact congrFun hq j
  · rw [Fin.append_right]
    exact congrFun hs j

private theorem lower_includeLower (q : Fin 8 → ZMod 2) : lower (includeLower q) = q := by
  funext i
  exact Fin.append_left _ _ _

private theorem upper_includeLower (q : Fin 8 → ZMod 2) : upper (includeLower q) = 0 := by
  funext i
  exact Fin.append_right _ _ _

private theorem includeLower_mem_matrix {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2)
    (phi : Fin d → ZMod 2) {q : Fin 8 → ZMod 2} (hq : q ∈ parity.ker) :
    includeLower q ∈ (matrix sumBasis phi).range := by
  have hmap : parity.ker.map includeLower ≤ (matrix sumBasis phi).range := by
    rw [← span_parityColumns, Submodule.map_span, matrix, Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨Fin.natAdd d j, ?_⟩
    simp only [columns, Fin.addCases_right]
    rfl
  exact hmap (Submodule.mem_map.mpr ⟨q, hq, rfl⟩)

private theorem sum_range_le_map_upper {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2)
    (phi : Fin d → ZMod 2) :
    (Fintype.linearCombination (ZMod 2) sumBasis).range ≤ (matrix sumBasis phi).range.map upper := by
  rw [Fintype.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine Submodule.mem_map.mpr ⟨columns sumBasis phi (j.castAdd 7), ?_, ?_⟩
  · rw [matrix, Fintype.range_linearCombination]
    exact Submodule.subset_span ⟨j.castAdd 7, rfl⟩
  · funext i
    change columns sumBasis phi (j.castAdd 7) (i.natAdd 8) = _
    simp only [columns, Fin.addCases_left, Fin.append_right]

private theorem exists_eq_matrix_range {d : ℕ} (R : Submodule (ZMod 2) (Fin 16 → ZMod 2))
    (sumBasis : Fin d → Fin 8 → ZMod 2)
    (hS : R.map upper = (Fintype.linearCombination (ZMod 2) sumBasis).range)
    (hL : R.comap includeLower = parity.ker) :
    ∃ phi : Fin d → ZMod 2, R = (matrix sumBasis phi).range := by
  classical
  have hlift (j : Fin d) : ∃ x ∈ R, upper x = sumBasis j := by
    have hj : sumBasis j ∈ R.map upper := by
      rw [hS, Fintype.range_linearCombination]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact Submodule.mem_map.mp hj
  choose lift hLift hUpper using hlift
  let phi (j : Fin d) := parity (lower (lift j))
  have hcol (j : Fin (d+7)) : columns sumBasis phi j ∈ R := by
    refine Fin.addCases (m := d) (n := 7) (fun i => ?_) (fun i => ?_) j
    · let q := lower (lift i) - Pi.single 0 (phi i)
      have hq : q ∈ parity.ker := LinearMap.mem_ker.mpr (by
        change parity (lower (lift i) - Pi.single 0 (phi i)) = 0
        rw [map_sub, parity_single]
        exact sub_self _)
      have hqR : includeLower q ∈ R := by
        change q ∈ R.comap includeLower
        rw [hL]
        exact hq
      have hEq : lift i - includeLower q = columns sumBasis phi (i.castAdd 7) := by
        simp only [columns, Fin.addCases_left]
        apply eq_append_of_layers
        · rw [map_sub, lower_includeLower]
          exact sub_sub_cancel _ _
        · rw [map_sub, upper_includeLower, sub_zero, hUpper]
      exact hEq ▸ R.sub_mem (hLift i) hqR
    · rw [columns, Fin.addCases_right]
      change parityColumn i ∈ R.comap includeLower
      rw [hL]
      exact parityColumn_mem i
  have hle : (matrix sumBasis phi).range ≤ R := by
    rw [matrix, Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hcol j
  refine ⟨phi, le_antisymm ?_ hle⟩
  intro x hx
  have hxu : upper x ∈ (Fintype.linearCombination (ZMod 2) sumBasis).range := by
    rw [← hS]
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp (sum_range_le_map_upper sumBasis phi hxu)
  have hz : upper (x-v) = 0 := by rw [map_sub, he, sub_self]
  have hEq : x-v = includeLower (lower (x-v)) := eq_append_of_layers rfl hz
  have hq : lower (x-v) ∈ parity.ker := by
    rw [← hL]
    change includeLower (lower (x-v)) ∈ R
    rw [← hEq]
    exact R.sub_mem hx (hle hv)
  have hm := includeLower_mem_matrix sumBasis phi hq
  rw [← hEq] at hm
  simpa only [sub_add_cancel] using (matrix sumBasis phi).range.add_mem hm hv

private theorem mem_matrix_zero {d : ℕ} (sumBasis : Fin d → Fin 8 → ZMod 2)
    (v : Fin 16 → ZMod 2) (hpar : parity (lower v) = 0)
    (hS : upper v ∈ (Fintype.linearCombination (ZMod 2) sumBasis).range) :
    v ∈ (matrix sumBasis 0).range := by
  let R := (matrix sumBasis 0).range
  obtain ⟨y, hy, hye⟩ := Submodule.mem_map.mp (sum_range_le_map_upper sumBasis 0 hS)
  have hRy : parity (lower y) = 0 := by
    have hle : R ≤ (parity.comp lower).ker := by
      change (matrix sumBasis 0).range ≤ _
      rw [matrix, Fintype.range_linearCombination]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      refine Fin.addCases (m := d) (n := 7) (fun i => ?_) (fun i => ?_) j
      · apply LinearMap.mem_ker.mpr
        change parity (lower (columns sumBasis 0 (i.castAdd 7))) = 0
        have hl : lower (columns sumBasis 0 (i.castAdd 7)) = Pi.single 0 (0 : ZMod 2) := by
          funext k
          change columns sumBasis 0 (i.castAdd 7) (k.castAdd 8) = _
          simp only [columns, Fin.addCases_left, Fin.append_left, Pi.zero_apply]
        rw [hl, parity_single]
      · rw [columns, Fin.addCases_right]
        apply LinearMap.mem_ker.mpr
        change parity (lower (includeLower (parityColumn i))) = 0
        rw [lower_includeLower]
        exact LinearMap.mem_ker.mp (parityColumn_mem i)
    exact LinearMap.mem_ker.mp (hle hy)
  have hz : upper (v-y) = 0 := by rw [map_sub, hye, sub_self]
  have hEq : v-y = includeLower (lower (v-y)) := eq_append_of_layers rfl hz
  have hq : lower (v-y) ∈ parity.ker := LinearMap.mem_ker.mpr (by
    rw [map_sub, map_sub, hpar, hRy, sub_zero])
  have hm := includeLower_mem_matrix sumBasis 0 hq
  rw [← hEq] at hm
  simpa only [sub_add_cancel] using R.add_mem hm hy

end Erdos1162.BinaryParityGraph

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryParityGraph

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

private theorem upper_pairCoordinates (x : I → ZMod 2) :
    upper (E.pairCoordinates x) = E.pairSum x := by
  funext j
  exact E.pairCoordinates_right x j

private theorem lower_pairCoordinates (x : I → ZMod 2) :
    lower (E.pairCoordinates x) = fun i => x (E.coordinateEquiv (i, 0)) := by
  funext j
  exact E.pairCoordinates_left x j

private theorem pairCoordinates_pairConstant (q : Fin 8 → ZMod 2) :
    E.pairCoordinates (E.pairConstant q) = includeLower q := by
  apply eq_append_of_layers
  · rw [E.lower_pairCoordinates]
    funext j
    change q (E.coordinateEquiv.symm (E.coordinateEquiv (j, 0))).1 = q j
    rw [E.coordinateEquiv.symm_apply_apply]
  · rw [E.upper_pairCoordinates]
    apply LinearMap.mem_ker.mp
    rw [E.pairSum_ker_eq_range_pairConstant]
    exact ⟨q, rfl⟩

/-- Recover the graph columns of the original row space from its literal
sum layer and its parity constant layer. -/
theorem exists_pairCoordinates_eq_parityGraph {d : ℕ}
    (W : Submodule (ZMod 2) (I → ZMod 2)) (sumBasis : Fin d → Fin 8 → ZMod 2)
    (hS : E.pairSumLayer W = (Fintype.linearCombination (ZMod 2) sumBasis).range)
    (hL : E.pairConstantLayer W = parity.ker) :
    ∃ phi : Fin d → ZMod 2, W.map E.pairCoordinates = (matrix sumBasis phi).range := by
  apply exists_eq_matrix_range _ sumBasis
  · rw [← Submodule.map_comp]
    have he : upper.comp E.pairCoordinates = E.pairSum := LinearMap.ext E.upper_pairCoordinates
    rw [he]
    exact hS
  · rw [← hL]
    ext q
    change (includeLower q ∈ W.map E.pairCoordinates ↔ E.pairConstant q ∈ W)
    rw [← E.pairCoordinates_pairConstant]
    constructor
    · intro h
      obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp h
      exact E.pairCoordinates_injective he ▸ hv
    · exact fun h => Submodule.mem_map.mpr ⟨E.pairConstant q, h, rfl⟩

/-- In the zero graph, zero lower parity and membership in the sum layer
suffice for membership of the original function. -/
theorem mem_of_zero_parityGraph {d : ℕ}
    {W : Submodule (ZMod 2) (I → ZMod 2)} {sumBasis : Fin d → Fin 8 → ZMod 2}
    (hzero : W.map E.pairCoordinates = (matrix sumBasis 0).range)
    (v : I → ZMod 2) (hpar : parity (fun i => v (E.coordinateEquiv (i, 0))) = 0)
    (hS : E.pairSum v ∈ (Fintype.linearCombination (ZMod 2) sumBasis).range) : v ∈ W := by
  have hmem := mem_matrix_zero sumBasis (E.pairCoordinates v)
    (by simpa only [E.lower_pairCoordinates] using hpar)
    (by simpa only [E.upper_pairCoordinates] using hS)
  rw [← hzero] at hmem
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hmem
  exact E.pairCoordinates_injective he ▸ hw

end Erdos1162.CyclicBlockCoordinates

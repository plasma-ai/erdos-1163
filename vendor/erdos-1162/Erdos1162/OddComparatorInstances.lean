module

public import Erdos1162.OddBlockComparator
public import Erdos1162.LargeNaturalAlternatingDeletion
import all Erdos1162.BoundedSemisimpleCover

/-!
# Instances of two-label comparators

`hasTwoLabelComparator_of_nonaffine_original_block` gives a comparator saving two labels for a
transitive action on at least two blocks of size at least two whose primitive component has a
nonabelian minimal normal subgroup. `hasTwoLabelComparator_of_alternating` applies to
`A_w ≤ U ≤ S_w` for `w ≥ 5`. `hasTwoLabelComparator_of_small_suborbit` treats primitive `U` not
containing `A_w` with a nonabelian minimal normal subgroup and a point stabilizer preserving a set
of one to three other points, and `hasTwoLabelComparator_of_odd_strict_cover` treats odd-degree
actions with a strict semisimple cover.
-/

public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- The nonabelian minimal normal subgroup of a primitive block component
supplies the transitive local group used in block compression. -/
theorem hasTwoLabelComparator_of_nonaffine_original_block {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal]
    (hP : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))
    (hmin : ∀ K : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})), K.Normal → K ≤ S → K = ⊥ ∨ K = S)
    (hnc : ¬ IsMulCommutative S) :
    HasTwoLabelComparator U := by
  let : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}) := hP
  have hfixed : fixedPoints S (b ⁻¹' {x₀}) ≠ Set.univ := by
    intro h
    have hone (m : S) : m = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have hx : x ∈ fixedPoints S (b ⁻¹' {x₀}) := by rw [h]; exact Set.mem_univ _
      exact (mem_fixedPoints.mp hx) m
    exact hnc ⟨⟨fun x y => by rw [hone x,one_mul,mul_one]⟩⟩
  let : IsPretransitive S (b ⁻¹' {x₀}) := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal S hnc hmin
  exact hasTwoLabelComparator_of_original_block U b hb x₀ hr hs S D

/-- The sign comparator covers every natural alternating or symmetric action
of degree at least five. -/
theorem hasTwoLabelComparator_of_alternating {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    HasTwoLabelComparator U := by
  obtain ⟨C,h⟩ := large_natural_alternating_quotient_comparison hw U hU
  refine ⟨2,by omega,C,2*(1+w.factorial^4)*w.factorial,2,?_⟩
  intro b J
  apply (h b J).trans
  apply Nat.mul_le_mul_right
  have h₁ : 1 ≤ (b+1)^2 := Nat.one_le_pow _ _ (by omega)
  have h₂ : b*(b+1) ≤ (b+1)^2 := by nlinarith
  have h₃ := Nat.mul_le_mul_right (w.factorial^4) h₂
  calc
    _ ≤ (2*((b+1)^2+(b+1)^2*w.factorial^4))*w.factorial := by gcongr
    _ = _ := by ring

/-- A point stabilizer preserving a disjoint nonempty set of at most three
points supplies the two-label comparator. -/
theorem hasTwoLabelComparator_of_small_suborbit {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (hproper : ¬ alternatingGroup (Fin w) ≤ U) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (x : Fin w) (s : Set (Fin w))
    (hxs : x ∉ s) (hpos : 0 < s.ncard) (hsmall : s.ncard ≤ 3)
    (hstable : ∀ g : stabilizer U x, (g.val : U) • s = s) : HasTwoLabelComparator U := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  obtain ⟨C,p,hp⟩ := quotient_has_small_suborbit_comparator U M hU hproper x s hxs hsmall hstable
  have hw : 2 ≤ w := by
    have h := Set.ncard_le_card (insert x s)
    rw [Set.ncard_insert_of_notMem hxs, Nat.card_fin] at h
    omega
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  exact hasTwoLabelComparator_of_semisimple (v := w-(s.ncard+1)) (by omega) U M D C p hp

/-- In odd local width the strict half-width inequality already saves two labels. -/
theorem hasTwoLabelComparator_of_odd_strict_cover {w : ℕ} (hw : Odd w)
    (U : Subgroup (Perm (Fin w))) (h : HasStrictSemisimpleCover U) :
    HasTwoLabelComparator U := by
  obtain ⟨M,hM,⟨D⟩,v,hv,C,p,hp⟩ := h
  obtain ⟨k,hk⟩ := hw
  exact hasTwoLabelComparator_of_semisimple (by omega) U M D C p hp

end Erdos1162

/-- info: 'Erdos1162.hasTwoLabelComparator_of_nonaffine_original_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.hasTwoLabelComparator_of_nonaffine_original_block

/-- info: 'Erdos1162.hasTwoLabelComparator_of_alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.hasTwoLabelComparator_of_alternating

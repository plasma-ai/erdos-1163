module

public import Erdos1163.PrimeOrderLabelLift
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index

/-!
# Label maps for alternating sections

Suppose `J ≤ Perm X` maps onto `Alt(Y)`, where `|Y| ≥ 3`, and every proper subgroup of `Alt(Y)` of
index at most `|X|` is a point stabilizer. Then some subgroup `L ≤ J` maps onto `Alt(Y)`, fixes the
complement of an invariant set `U` pointwise, and admits an equivariant map `U → Y` with common
fibre size `b` satisfying `b * |Y| ≤ |X|` (`exists_alternating_section_label_map`). The proof
chooses `L` minimal among the subgroups that still map onto `Alt(Y)`.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

private theorem exists_minimal_alternating_section {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {J : Subgroup (Perm X)} (f : J →* alternatingGroup Y)
    (hf : Function.Surjective f) :
    ∃ (L : Subgroup (Perm X)) (hL : L ≤ J),
      Function.Surjective (f.comp (Subgroup.inclusion hL)) ∧
      ∀ K : Subgroup L,
        Function.Surjective ((f.comp (Subgroup.inclusion hL)).comp K.subtype) → K = ⊤ := by
  classical
  let P (k : ℕ) : Prop := ∃ (L : Subgroup (Perm X)) (hL : L ≤ J),
    Function.Surjective (f.comp (Subgroup.inclusion hL)) ∧ Nat.card L = k
  have hP : ∃ k, P k := ⟨Nat.card J, J, le_rfl, hf, rfl⟩
  obtain ⟨L, hL, hsurj, hcard⟩ := Nat.find_spec hP
  refine ⟨L, hL, hsurj, fun K hK => ?_⟩
  let V := K.map L.subtype
  have hV : V ≤ J := (Subgroup.map_subtype_le K).trans hL
  have hg : Function.Surjective (f.comp (Subgroup.inclusion hV)) := by
    intro y
    obtain ⟨x, rfl⟩ := hK y
    exact ⟨⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩, rfl⟩
  have hVK : Nat.card V = Nat.card K :=
    (Nat.card_congr (K.equivMapOfInjective L.subtype L.subtype_injective).toEquiv).symm
  have hmin := Nat.find_min' hP (show P (Nat.card V) from ⟨V, hV, hg, rfl⟩)
  rw [← hcard, hVK] at hmin
  exact (Subgroup.card_eq_iff_eq_top K).mp
    (le_antisymm (Nat.card_le_card_of_injective K.subtype K.subtype_injective) hmin)

/-- In a minimal subgroup surjecting onto an alternating group, every
nontrivial orbit labels onto the natural action when its proper stabilizer
images have small index. The combined label map has equal-sized fibres. -/
theorem exists_alternating_section_label_map {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {J : Subgroup (Perm X)}
    (f : J →* alternatingGroup Y) (hf : Function.Surjective f) (hY : 3 ≤ Nat.card Y)
    (hindex : ∀ K : Subgroup (alternatingGroup Y), K ≠ ⊤ → K.index ≤ Nat.card X →
      ∃ y : Y, K = stabilizer (alternatingGroup Y) y) :
    ∃ (L : Subgroup (Perm X)) (_ : L ≤ J) (g : L →* alternatingGroup Y),
      Function.Surjective g ∧ ∃ (U : SubMulAction L X) (label : U → Y) (b : ℕ),
        (∀ (a : L) {x : X}, x ∉ U → (a : Perm X) x = x) ∧
        (∀ (a : L) (x : U), label (a • x) = (g a : Perm Y) (label x)) ∧
        (∀ y : Y, Nat.card {x : U // label x = y} = b) ∧
        b * Nat.card Y ≤ Nat.card X := by
  classical
  obtain ⟨L, hL, hg, hmin⟩ := exists_minimal_alternating_section f hf
  let g := f.comp (Subgroup.inclusion hL)
  let F : SubMulAction L X := fixedPointsSubMulOfNormal (H := (⊤ : Subgroup L))
  let U := Fᶜ
  have houtside (a : L) {x : X} (hx : x ∉ U) : (a : Perm X) x = x := by
    have hxF : x ∈ F := by
      change ¬ ¬ x ∈ F at hx
      exact Classical.byContradiction hx
    change x ∈ fixedPoints (⊤ : Subgroup L) X at hxF
    exact mem_fixedPoints.mp hxF (⟨a, Subgroup.mem_top _⟩ : (⊤ : Subgroup L))
  have hpoint (x : U) : ∃ y : Y,
      (stabilizer L x.val).map g = stabilizer (alternatingGroup Y) y := by
    let K := stabilizer L x.val
    apply hindex
    · intro he
      have hsurj : Function.Surjective (g.comp K.subtype) := by
        intro y
        have hy : y ∈ K.map g := he.symm ▸ Subgroup.mem_top y
        obtain ⟨a, ha, rfl⟩ := hy
        exact ⟨⟨a, ha⟩, rfl⟩
      have hK := hmin K hsurj
      apply x.property
      change (x : X) ∈ fixedPoints (⊤ : Subgroup L) X
      intro a
      exact mem_stabilizer_iff.mp (hK.symm ▸ Subgroup.mem_top a.val : a.val ∈ K)
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K)))
        (K.index_map_dvd hg)
      have hK : K.index ≤ Nat.card X := by
        rw [show K = stabilizer L x.val from rfl, index_stabilizer]
        exact Set.ncard_le_card _
      exact hle.trans hK
  let O := orbitRel.Quotient L U
  let q (x : U) : O := Quotient.mk'' x
  let y (o : O) : Y := (hpoint o.out).choose
  have hy (o : O) : (stabilizer L (o.out : U).val).map g =
      stabilizer (alternatingGroup Y) (y o) := (hpoint o.out).choose_spec
  have htransport (x : U) : ∃ a : L, a • (q x).out = x := by
    have hr : orbitRel L U (q x).out x := Quotient.exact (Quotient.out_eq (q x))
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp hr
    exact ⟨a⁻¹, inv_smul_eq_iff.mpr ha.symm⟩
  let a (x : U) : L := (htransport x).choose
  have ha (x : U) : a x • (q x).out = x := (htransport x).choose_spec
  let label (x : U) : Y := g (a x) • y (q x)
  have hlabel (c : L) (x : U) : label (c • x) = g c • label x := by
    have hq : q (c • x) = q x := orbitRel.Quotient.quotient_smul_eq
    have ha' : a (c • x) • (q x).out = c • x := by rw [← hq]; exact ha _
    let k := (a (c • x))⁻¹ * c * a x
    have hk : k • (q x).out = (q x).out := by
      calc
        _ = (a (c • x))⁻¹ • (c • (a x • (q x).out)) := by simp only [k, mul_smul]
        _ = (a (c • x))⁻¹ • (c • x) := by rw [ha]
        _ = _ := inv_smul_eq_iff.mpr ha'.symm
    have hmem : g k ∈ (stabilizer L ((q x).out : U).val).map g :=
      ⟨k, mem_stabilizer_iff.mpr (congrArg Subtype.val hk), rfl⟩
    rw [hy] at hmem
    have he := congrArg (fun z : Y => g (a (c • x)) • z) (mem_stabilizer_iff.mp hmem)
    have hlabel' : g (a (c • x)) • y (q x) = g c • (g (a x) • y (q x)) := by
      simpa only [k, map_mul, map_inv, mul_smul, smul_inv_smul] using he.symm
    simpa only [label, hq] using hlabel'
  let _ : IsPretransitive (alternatingGroup Y) Y := alternatingGroup.isPretransitive_of_three_le_card Y hY
  let y₀ : Y := Classical.choice (Nat.card_pos_iff.mp (by omega : 0 < Nat.card Y)).1
  let b := Nat.card {x : U // label x = y₀}
  have hfibre (z : Y) : Nat.card {x : U // label x = z} = b := by
    obtain ⟨w, hw⟩ := exists_smul_eq (alternatingGroup Y) z y₀
    obtain ⟨a, rfl⟩ := hg w
    let s : Perm U := MulAction.toPerm a
    let t : Perm Y := g a
    apply Nat.card_congr (s.subtypeEquiv (fun x => ?_))
    change label x = z ↔ label (a • x) = y₀
    rw [hlabel, ← hw]
    exact t.injective.eq_iff.symm
  refine ⟨L, hL, g, hg, U, label, b, houtside, hlabel, hfibre, ?_⟩
  calc
    b * Nat.card Y = ∑ z : Y, Nat.card {x : U // label x = z} := by
      simp only [hfibre, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        Nat.nsmul_eq_mul, Nat.mul_comm]
    _ = Nat.card (Σ z : Y, {x : U // label x = z}) := Nat.card_sigma.symm
    _ = Nat.card U := Nat.card_congr (Equiv.sigmaFiberEquiv label)
    _ ≤ Nat.card X := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end Erdos1163

module

public import Erdos1162.CriticalCyclicFourOrbitCover
public import Erdos1162.CyclicFourSupportRecovery
public import Erdos1162.OddZeroDefectOrbitGeometry
import all Erdos1162.BinarySmallOrbitRecognition

/-!
# Noncritical or wide orbits of fixed-point-free binary actions

Defines a marked transitive eight-point binary orbit containing a point with no even critical chart
(`HasNoncriticalBinaryEightOrbit`). In a fixed-point-free binary action, every orbit with fewer than
eight points has a regular cyclic-four support or an even critical chart at each point, so if these
two types do not cover the action, there is a noncritical eight-point orbit or a transitive binary
orbit of width at least `16`
(`IsNativeFixedPointFreeBinary.hasNoncriticalEightOrWideOrbit_of_not_cover`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The marked eight-point binary orbit has no critical chart on its support. -/
def HasNoncriticalBinaryEightOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n),
    IsPretransitive U (Fin 8) ∧ IsPGroup 2 U ∧ InducesLocalAction H u U ∧
      ∃ x ∈ Set.range u, ¬ HasEvenCriticalOrbitAt H x

/-- Every actual orbit smaller than eight in a fixed-point-free binary
action admits a critical chart or a regular cyclic-four chart at its point. -/
theorem IsNativeFixedPointFreeBinary.hasCriticalOrCyclicFourOrbitAt_of_card_lt_eight {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : IsNativeFixedPointFreeBinary H) (x : Fin n)
    (hs : Nat.card (orbit H x) < 8) :
    (∃ S ∈ regularCyclicFourSupports H, x ∈ S) ∨ HasEvenCriticalOrbitAt H x := by
  obtain ⟨k,hk⟩ := hH.1.card_orbit x
  have hklt : k < 3 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hk]
    exact hs
  obtain ⟨g,hg⟩ := hH.2 x
  let p : orbit H x := ⟨x,mem_orbit_self x⟩
  let q : orbit H x := g • p
  have hpq : p ≠ q := fun he => hg (congrArg Subtype.val he).symm
  let : Nontrivial (orbit H x) := ⟨⟨p,q,hpq⟩⟩
  have hk0 : k ≠ 0 := by
    intro h0
    let : Fintype (orbit H x) := Fintype.ofFinite _
    have hpos : 1 < Nat.card (orbit H x) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    rw [hk,h0,pow_zero] at hpos
    exact (lt_irrefl 1) hpos
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · let e := Finite.equivFinOfCardEq (show Nat.card (orbit H x) = 2 from hk)
    let U := (binaryOrbitChartMap e).range
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    let : IsPretransitive U (Fin 2) := hU
    have hd : 2 ∣ Nat.card U := by
      have hi := (stabilizer U (0 : Fin 2)).index_dvd_card
      rwa [index_stabilizer_of_transitive U (0 : Fin 2),Nat.card_fin] at hi
    have htop : Nat.card (⊤ : Subgroup (Perm (Fin 2))) = 2 := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv,Nat.card_perm,Nat.card_fin]
      decide
    have ht : U = ⊤ := by
      apply Subgroup.eq_of_le_of_card_ge le_top
      rw [htop]
      exact Nat.le_of_dvd Nat.card_pos hd
    refine Or.inr ⟨2,u,by decide,hu,?_⟩
    change InducesLocalAction H u (⊤ : Subgroup (Perm (Fin 2)))
    exact ht ▸ hmark
  · let e := Finite.equivFinOfCardEq (show Nat.card (orbit H x) = 4 from hk)
    let U := (binaryOrbitChartMap e).range
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    let : IsPretransitive U (Fin 4) := hU
    have hbinary : IsPGroup 2 U :=
      hH.1.of_surjective _ (binaryOrbitChartMap e).rangeRestrict_surjective
    rcases binary_four_conjugate_or_cyclic U hbinary with ⟨d,hd⟩ | hk | hcyclic
    · obtain ⟨_,v,hv,hD⟩ := binaryOrbitChart_mark (e.trans d)
      have heq : (binaryOrbitChartMap (e.trans d)).range = dihedralBlock := by
        change ((MulAut.conj d).toMonoidHom.comp (binaryOrbitChartMap e)).range = _
        rwa [MonoidHom.range_comp]
      refine Or.inr ⟨0,v,by decide,hv,?_⟩
      change InducesLocalAction H v dihedralBlock
      exact heq ▸ hD
    · refine Or.inr ⟨1,u,by decide,hu,?_⟩
      change InducesLocalAction H u kleinBlock
      exact hk ▸ hmark
    · let := hcyclic
      exact Or.inl ⟨Set.range u,regularCyclicFourSupport_of_local_action hmark,hu⟩

/-- A point outside both permitted small types lies on an actual noncritical
eight-point orbit or on a binary orbit of width at least sixteen. -/
theorem IsNativeFixedPointFreeBinary.hasNoncriticalEightOrWideOrbit_of_not_cover {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : IsNativeFixedPointFreeBinary H)
    (hcover : ¬ HasCyclicFourOrEvenCriticalOrbitCover H) :
    HasNoncriticalBinaryEightOrbit H ∨
      ∃ (w : ℕ) (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n),
        16 ≤ w ∧ IsPretransitive U (Fin w) ∧ IsPGroup 2 U ∧ InducesLocalAction H u U := by
  classical
  have hx : ∃ x : Fin n, ¬ ((∃ S ∈ regularCyclicFourSupports H, x ∈ S) ∨
      HasEvenCriticalOrbitAt H x) := not_forall.mp hcover
  obtain ⟨x,hx⟩ := hx
  have hw : 8 ≤ Nat.card (orbit H x) :=
    le_of_not_gt fun hs => hx (hH.hasCriticalOrCyclicFourOrbitAt_of_card_lt_eight x hs)
  obtain ⟨k,hk⟩ := hH.1.card_orbit x
  have hk3 : 3 ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hk]
    exact hw
  have hwidth : Nat.card (orbit H x) = 8 ∨ 16 ≤ Nat.card (orbit H x) := by
    rcases eq_or_lt_of_le hk3 with rfl | hk4
    · exact Or.inl hk
    · right
      rw [hk]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k by omega)
  rcases hwidth with h8 | h16
  · let e := Finite.equivFinOfCardEq h8
    obtain ⟨hU,u,hu,hmark⟩ := binaryOrbitChart_mark e
    have hbinary : IsPGroup 2 (binaryOrbitChartMap e).range :=
      hH.1.of_surjective _ (binaryOrbitChartMap e).rangeRestrict_surjective
    exact Or.inl ⟨_,u,hU,hbinary,hmark,x,hu,(not_or.mp hx).2⟩
  · let e := Finite.equivFin (orbit H x)
    obtain ⟨hU,u,_,hmark⟩ := binaryOrbitChart_mark e
    have hbinary : IsPGroup 2 (binaryOrbitChartMap e).range :=
      hH.1.of_surjective _ (binaryOrbitChartMap e).rangeRestrict_surjective
    exact Or.inr ⟨_,_,u,h16,hU,hbinary,hmark⟩

/-- info: 'Erdos1162.IsNativeFixedPointFreeBinary.hasNoncriticalEightOrWideOrbit_of_not_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsNativeFixedPointFreeBinary.hasNoncriticalEightOrWideOrbit_of_not_cover

end Erdos1162

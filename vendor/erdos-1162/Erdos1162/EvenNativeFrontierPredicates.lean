module

public import Erdos1162.EvenCriticalOrbitCover
public import Erdos1162.TransitiveConstituent
public import Erdos1162.SymmetricBlocks
public import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Native predicates for the even-degree frontier

Defines the orbit counts `actualOrbitCount H d` and the native families of the even frontier: binary
orbit factors (equivalent to `H` being a `2`-group, `hasBinaryOrbitFactors_iff_isPGroup`),
fixed-point-free binary groups, noncritical binary groups, full three-point orbits, the marker
profile and the positive marker defect. In a marker profile, `n` is congruent mod two to the number
of three-point and one-point orbits (`FitsNativeMarkerProfile.orbitCount_modEq`), and at even degree
a marker profile without positive defect is a fixed-point-free `2`-group
(`FitsNativeMarkerProfile.isNativeFixedPointFreeBinary_of_zero_defect`).
-/

@[expose] public section

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

/-- The number of actual orbit subsets of a given cardinality. -/
noncomputable def actualOrbitCount {n : ℕ} (H : Subgroup (Perm (Fin n))) (d : ℕ) : ℕ :=
  Nat.card {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = d}

/-- The original action is binary when every actual orbit image is a two-group. -/
def HasBinaryOrbitFactors {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ o : orbitRel.Quotient H (Fin n), IsPGroup 2 (transitiveConstituent H o)

/-- The faithful product of the actual restrictions detects whether the
original permutation subgroup is a two-group. -/
theorem hasBinaryOrbitFactors_iff_isPGroup {n : ℕ} (H : Subgroup (Perm (Fin n))) :
    HasBinaryOrbitFactors H ↔ IsPGroup 2 H := by
  constructor
  · intro h
    classical
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fintype (orbitRel.Quotient H (Fin n)) := Fintype.ofFinite _
    choose k hk using fun o => (h o).exists_card_eq
    have hproduct : IsPGroup 2 (∀ o : orbitRel.Quotient H (Fin n),
        transitiveConstituent H o) := by
      apply IsPGroup.of_card (n := ∑ o, k o)
      simp only [Nat.card_pi, hk, Finset.prod_pow_eq_pow_sum]
    exact hproduct.of_injective (simultaneousRestriction H (Fin n))
      (simultaneousRestriction_injective (G := H))
  · intro h o
    exact h.of_surjective (toTransitiveConstituent H o) (toTransitiveConstituent_surjective o)

/-- The complete fixed-point-free binary family on the original labels. -/
def IsNativeFixedPointFreeBinary {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  IsPGroup 2 H ∧ ∀ x : Fin n, ∃ g : H, g.val x ≠ x

/-- The binary deletion family excludes every full critical block profile. -/
def IsNativeNoncriticalBinary {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  IsNativeFixedPointFreeBinary H ∧ ¬ HasEvenCriticalOrbitCover H

/-- An actual orbit is a marker exactly when its action is the full
symmetric action on three points. -/
def IsFullThreePointOrbit {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (o : orbitRel.Quotient H (Fin n)) : Prop :=
  Nat.card o.orbit = 3 ∧ transitiveConstituent H o = ⊤

theorem isFullThreePointOrbit_iff_relabel {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (o : orbitRel.Quotient H (Fin n)) :
    IsFullThreePointOrbit o ↔ ∃ e : Fin 3 ≃ o.orbit,
      (symmetricBlock 3).map e.permCongrHom.toMonoidHom = transitiveConstituent H o := by
  constructor
  · rintro ⟨hcard, htop⟩
    let e : Fin 3 ≃ o.orbit := (Finite.equivFinOfCardEq hcard).symm
    exact ⟨e, (Subgroup.map_top_of_surjective _ e.permCongrHom.surjective).trans htop.symm⟩
  · rintro ⟨e, he⟩
    exact ⟨(Nat.card_congr e.symm).trans (Nat.card_fin 3),
      he.symm.trans (Subgroup.map_top_of_surjective _ e.permCongrHom.surjective)⟩

/-- Every actual orbit image is a two-group or the natural full
symmetric action on three points. -/
def FitsNativeMarkerProfile {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ o : orbitRel.Quotient H (Fin n),
    IsPGroup 2 (transitiveConstituent H o) ∨ IsFullThreePointOrbit o

/-- The forward marker row covers the positive parity-adjusted defect. -/
def HasNativePositiveMarkerDefect {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  FitsNativeMarkerProfile H ∧ 1 ≤ (actualOrbitCount H 3 + actualOrbitCount H 1 - n % 2) / 2

private theorem orbit_card_pow_two_of_binary {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (o : orbitRel.Quotient H (Fin n)) (h : IsPGroup 2 (transitiveConstituent H o)) :
    ∃ k : ℕ, Nat.card o.orbit = 2 ^ k := by
  let u : o.orbit := ⟨o.out, (orbitRel.Quotient.mem_orbit).mpr (Quotient.out_eq' o)⟩
  let : IsPretransitive (transitiveConstituent H o) o.orbit := by
    constructor
    intro x y
    obtain ⟨g, hg⟩ := exists_smul_eq H x y
    exact ⟨toTransitiveConstituent H o g, hg⟩
  obtain ⟨k, hk⟩ := h.card_orbit u
  rw [orbit_eq_univ, Nat.card_univ] at hk
  exact ⟨k, hk⟩

/-- In a marker profile, only the singleton and full three-point orbits
contribute to parity. -/
theorem FitsNativeMarkerProfile.orbitCount_modEq {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : FitsNativeMarkerProfile H) :
    n ≡ actualOrbitCount H 3 + actualOrbitCount H 1 [MOD 2] := by
  classical
  let I := orbitRel.Quotient H (Fin n)
  let : Fintype I := Fintype.ofFinite _
  let indicator (d : ℕ) (o : I) : ℕ := if Nat.card o.orbit = d then 1 else 0
  have hindicator (d : ℕ) : ∑ o : I, indicator d o = actualOrbitCount H d := by
    let S : Finset I := Finset.univ.filter (fun o => Nat.card o.orbit = d)
    have hS (o : I) : o ∈ S ↔ Nat.card o.orbit = d := by simp only [S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    calc
      _ = S.card := by
        simp only [indicator, S, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = _ := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight hS)
  have htotal : ∑ o : I, Nat.card o.orbit = n := by
    simpa only [Nat.card_sigma, Nat.card_fin] using
      Nat.card_congr (selfEquivSigmaOrbits' H (Fin n)).symm
  have hterm (o : I) : Nat.card o.orbit ≡ indicator 3 o + indicator 1 o [MOD 2] := by
    rcases h o with hb | hm
    · obtain ⟨k, hk⟩ := orbit_card_pow_two_of_binary o hb
      cases k with
      | zero =>
        simp only [indicator, hk, pow_zero]
        decide
      | succ k =>
        have hd : 2 ∣ Nat.card o.orbit := by
          rw [hk, pow_succ]
          exact dvd_mul_left 2 (2 ^ k)
        have h1 : Nat.card o.orbit ≠ 1 := by omega
        have h3 : Nat.card o.orbit ≠ 3 := by omega
        simpa only [indicator, ite_eq_right h1, ite_eq_right h3, add_zero] using Nat.modEq_zero_iff_dvd.mpr hd
    · simp only [indicator, hm.1]
      decide
  have hs := Nat.ModEq.sum (s := (Finset.univ : Finset I)) (fun o _ => hterm o)
  rwa [htotal, Finset.sum_add_distrib, hindicator, hindicator] at hs

private theorem orbit_card_ne_of_actualOrbitCount_eq_zero {n : ℕ}
    {H : Subgroup (Perm (Fin n))} {d : ℕ} (h : actualOrbitCount H d = 0)
    (o : orbitRel.Quotient H (Fin n)) : Nat.card o.orbit ≠ d := by
  intro hd
  have hpos : 0 < actualOrbitCount H d := by
    unfold actualOrbitCount
    exact Nat.card_pos_iff.mpr ⟨⟨⟨o, hd⟩⟩, inferInstance⟩
  exact (Nat.ne_of_gt hpos) h

/-- At even degree the zero-defect marker branch is an actual fixed-point-free
two-group. -/
theorem FitsNativeMarkerProfile.isNativeFixedPointFreeBinary_of_zero_defect {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (heven : Even n) (h : FitsNativeMarkerProfile H)
    (hzero : ¬ HasNativePositiveMarkerDefect H) : IsNativeFixedPointFreeBinary H := by
  classical
  obtain ⟨r, hr⟩ := heven
  have hsmall : ¬ 1 ≤ (actualOrbitCount H 3 + actualOrbitCount H 1 - n % 2) / 2 :=
    fun hp => hzero ⟨h, hp⟩
  have hparity := h.orbitCount_modEq
  change n % 2 = (actualOrbitCount H 3 + actualOrbitCount H 1) % 2 at hparity
  have h1 : actualOrbitCount H 1 = 0 := by omega
  have h3 : actualOrbitCount H 3 = 0 := by omega
  refine ⟨(hasBinaryOrbitFactors_iff_isPGroup H).mp ?_, ?_⟩
  · intro o
    rcases h o with hb | hm
    · exact hb
    · exact (orbit_card_ne_of_actualOrbitCount_eq_zero h3 o hm.1).elim
  · intro x
    by_contra! hx
    let o : orbitRel.Quotient H (Fin n) := Quotient.mk'' x
    have hf : x ∈ fixedPoints H (Fin n) := mem_fixedPoints.mpr hx
    apply orbit_card_ne_of_actualOrbitCount_eq_zero h1 o
    rw [show o.orbit = orbit H x from rfl, Nat.card_eq_fintype_card]
    exact mem_fixedPoints_iff_card_orbit_eq_one.mp hf

end Erdos1162

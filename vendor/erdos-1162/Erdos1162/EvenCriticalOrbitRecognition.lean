module

public import Erdos1162.CriticalProfileChartNormalization
public import Erdos1162.ChartConjugacy
public import Erdos1162.CanonicalRecovery
import Mathlib.Algebra.BigOperators.Fin

/-!
# Profile product charts from even critical orbits

`HasEvenCriticalOrbitCharts H` says that each orbit of `H` carries one of the four even critical
profile actions. Grouping the orbits by type, a subgroup of `S_{2R}` with such charts is the image,
under a labelled profile chart, of a subgroup of the profile action product that projects onto every
local group (`exists_even_profileProductChart`).
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- Each actual orbit has one of the four specified even permutation actions. -/
def HasEvenCriticalOrbitCharts {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ o : Quotient (MulAction.orbitRel H (Fin n)),
    ∃ (i : Fin 6) (e : Fin (profileOrbitDegree i) ≃ OrbitBlock (MulAction.orbitRel H (Fin n)) o),
      i.val < 4 ∧ IsOrbitChart H (profileBlock i).group (fun x => (e x).val)

private theorem exists_profileProduct_of_charts {R : ℕ}
    (H : Subgroup (Perm (Fin (2 * R)))) (p : ↥(profileFiber R false))
    (label : (Σ b : ProfileBlock false p.val, Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R))
    (hcharts : ∀ b : ProfileBlock false p.val,
      IsOrbitChart H (profileBlock b.1).group (fun x => label ⟨b, x⟩)) :
    ∃ J : Subgroup (ProfileActionProduct p), HasFullProfileProductProjections p J ∧
      J.map (profileProductChartHom p label) = H := by
  classical
  let f := profileProductChartHom p label
  have hpoint (t : ProfileActionProduct p) (b : ProfileBlock false p.val)
      (x : Fin (profileOrbitDegree b.1)) :
      f t (label ⟨b, x⟩) = label ⟨b, (t b).val x⟩ :=
    labelledPermHom_apply_block label _ b x
  have hrestrict (g : H) : ∃ t : ProfileActionProduct p, f t = g.val := by
    have h (b : ProfileBlock false p.val) :
        ∃ a : (profileBlock b.1).group, ∀ x, g.val (label ⟨b, x⟩) = label ⟨b, a.val x⟩ :=
      (hcharts b).restrict g
    choose t ht using h
    refine ⟨t, ?_⟩
    apply Equiv.ext
    intro z
    obtain ⟨⟨b, x⟩, rfl⟩ := label.surjective z
    exact (hpoint t b x).trans (ht b x).symm
  refine ⟨H.comap f, ?_, ?_⟩
  · intro b a
    obtain ⟨g, hg⟩ := (hcharts b).lift a
    obtain ⟨t, ht⟩ := hrestrict g
    refine ⟨⟨t, show f t ∈ H from ht.symm ▸ g.property⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact (hcharts b).injective
      ((hpoint t b x).symm.trans ((congrArg (fun v : Perm (Fin (2 * R)) =>
        v (label ⟨b, x⟩)) ht).trans (hg x)))
  · ext g
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hg
      obtain ⟨t, ht⟩ := hrestrict ⟨g, hg⟩
      exact ⟨t, show f t ∈ H from ht.symm ▸ hg, ht⟩

/-- Group the actual orbits by type and realize their joint action on a labelled
profile chart, with full projection to every local permutation group. -/
theorem exists_even_profileProductChart {R : ℕ}
    (H : Subgroup (Perm (Fin (2 * R)))) (h : HasEvenCriticalOrbitCharts H) :
    ∃ (p : ↥(profileFiber R false))
      (label : (Σ b : ProfileBlock false p.val, Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R))
      (J : Subgroup (ProfileActionProduct p)),
      HasFullProfileProductProjections p J ∧ J.map (profileProductChartHom p label) = H := by
  classical
  let π := MulAction.orbitRel H (Fin (2 * R))
  change ∀ o : Quotient π, ∃ (i : Fin 6) (e : Fin (profileOrbitDegree i) ≃ OrbitBlock π o),
    i.val < 4 ∧ IsOrbitChart H (profileBlock i).group (fun x => (e x).val) at h
  choose kind localLabel hkind hlocal using h
  let F (i : Fin 6) := {o : Quotient π // kind o = i}
  let m (i : Fin 6) := Nat.card (F i)
  let enumerate (i : Fin 6) : Fin (m i) ≃ F i :=
    (Finite.equivFinOfCardEq (show Nat.card (F i) = m i from rfl)).symm
  let chartOnOrbit (i : Fin 6) (o : F i) : Fin (profileOrbitDegree i) ≃ OrbitBlock π o.val := by
    rcases o with ⟨c, rfl⟩
    exact localLabel c
  have hlocal' (i : Fin 6) (o : F i) :
      IsOrbitChart H (profileBlock i).group (fun x => (chartOnOrbit i o x).val) := by
    rcases o with ⟨c, rfl⟩
    exact hlocal c
  let chart (a : Fin 6 → ℕ) (e : ∀ i, Fin (a i) ≃ F i) :
      (Σ b : (Σ i : Fin 6, Fin (a i)), Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R) :=
    (Equiv.sigmaCongr
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv kind))
      (fun b => chartOnOrbit b.1 (e b.1 b.2))).trans (orbitBlockLabel π)
  have hcard : (∑ i : Fin 6, m i * profileOrbitDegree i) = 2 * R := by
    let reassociate : (Σ i : Fin 6, Fin (m i) × Fin (profileOrbitDegree i)) ≃
        (Σ b : (Σ i : Fin 6, Fin (m i)), Fin (profileOrbitDegree b.1)) :=
      ⟨fun ⟨i, j, x⟩ => ⟨⟨i, j⟩, x⟩, fun ⟨⟨i, j⟩, x⟩ => ⟨i, j, x⟩,
        fun _ => rfl, fun _ => rfl⟩
    simpa only [Nat.card_sigma, Nat.card_prod, Nat.card_fin] using
      Nat.card_congr (reassociate.trans (chart m enumerate))
  have hzero (i : Fin 6) (hi : ¬ i.val < 4) : m i = 0 := by
    let : IsEmpty (F i) := ⟨fun o => hi (o.property ▸ hkind o.val)⟩
    exact Nat.card_of_isEmpty
  have hfour : m 4 = 0 := hzero 4 (by decide)
  have hfive : m 5 = 0 := hzero 5 (by decide)
  let raw : OrbitProfile := ((((m 0, m 1), m 2), m 3), false)
  have hraw : raw ∈ profileFiber R false := by
    apply mem_profileFiber.mpr
    refine ⟨by simp [raw], ?_⟩
    simp [Fin.sum_univ_succ, profileOrbitDegree, hfour, hfive] at hcard
    simp [raw, profileRank, lightDegree]
    omega
  let p : ↥(profileFiber R false) := ⟨raw, hraw⟩
  have hmult (i : Fin 6) : profileMultiplicity false p.val i = m i := by
    fin_cases i <;> simp [p, raw, profileMultiplicity, hfour, hfive]
  let e (i : Fin 6) : Fin (profileMultiplicity false p.val i) ≃ F i :=
    (finCongr (hmult i)).trans (enumerate i)
  let label := chart (profileMultiplicity false p.val) e
  have hcharts (b : ProfileBlock false p.val) :
      IsOrbitChart H (profileBlock b.1).group (fun x => label ⟨b, x⟩) :=
    hlocal' b.1 (e b.1 b.2)
  obtain ⟨J, hJ, heq⟩ := exists_profileProduct_of_charts H p label hcharts
  exact ⟨p, label, J, hJ, heq⟩

end Erdos1162

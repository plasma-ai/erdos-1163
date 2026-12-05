module

public import Erdos1162.CriticalProfileChartNormalization
public import Erdos1162.CriticalProfileRawChart
public import Erdos1162.ChartConjugacy
public import Erdos1162.CanonicalRecovery
import Mathlib.Algebra.BigOperators.Fin

/-!
# Recognition of odd critical profiles from orbit charts

Defines `HasOddCriticalOrbitCharts`: each orbit has a critical block chart and exactly one orbit is
a full symmetric triple or a singleton. `exists_odd_profileProductChart` groups the orbits by type
and realizes the joint action on a labelled profile chart with full projection to every local group,
and `hasRealizedCriticalProfile_of_oddOrbitCharts` deduces `HasRealizedCriticalProfile n H` for odd
`n`.
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- Each actual orbit has a critical block chart and exactly one orbit is
a full symmetric triple or a singleton. -/
def HasOddCriticalOrbitCharts {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ kind : Quotient (MulAction.orbitRel H (Fin n)) → Fin 6,
    Nat.card {o // kind o = 4} + Nat.card {o // kind o = 5} = 1 ∧
    ∀ o, ∃ e : Fin (profileOrbitDegree (kind o)) ≃ OrbitBlock (MulAction.orbitRel H (Fin n)) o,
      IsOrbitChart H (profileBlock (kind o)).group (fun x => (e x).val)

private theorem exists_profileProduct_of_charts {R : ℕ}
    (H : Subgroup (Perm (Fin (2 * R + 1)))) (p : ↥(profileFiber R true))
    (label : (Σ b : ProfileBlock true p.val, Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R + 1))
    (hcharts : ∀ b : ProfileBlock true p.val,
      IsOrbitChart H (profileBlock b.1).group (fun x => label ⟨b, x⟩)) :
    ∃ J : Subgroup (ProfileActionProduct p), HasFullProfileProductProjections p J ∧
      J.map (profileProductChartHom p label) = H := by
  classical
  let f := profileProductChartHom p label
  have hpoint (t : ProfileActionProduct p) (b : ProfileBlock true p.val)
      (x : Fin (profileOrbitDegree b.1)) :
      f t (label ⟨b, x⟩) = label ⟨b, (t b).val x⟩ :=
    labelledPermHom_apply_block label _ b x
  have hrestrict (g : H) : ∃ t : ProfileActionProduct p, f t = g.val := by
    have h (b : ProfileBlock true p.val) :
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
      ((hpoint t b x).symm.trans ((congrArg (fun v : Perm (Fin (2 * R + 1)) =>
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
theorem exists_odd_profileProductChart {R : ℕ}
    (H : Subgroup (Perm (Fin (2 * R + 1)))) (h : HasOddCriticalOrbitCharts H) :
    ∃ (p : ↥(profileFiber R true))
      (label : (Σ b : ProfileBlock true p.val, Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R + 1))
      (J : Subgroup (ProfileActionProduct p)),
      HasFullProfileProductProjections p J ∧ J.map (profileProductChartHom p label) = H := by
  classical
  let π := MulAction.orbitRel H (Fin (2 * R + 1))
  obtain ⟨kind,hodd,h⟩ := h
  choose localLabel hlocal using h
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
      (Σ b : (Σ i : Fin 6, Fin (a i)), Fin (profileOrbitDegree b.1)) ≃ Fin (2 * R + 1) :=
    (Equiv.sigmaCongr
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv kind))
      (fun b => chartOnOrbit b.1 (e b.1 b.2))).trans (orbitBlockLabel π)
  have hcard : (∑ i : Fin 6, m i * profileOrbitDegree i) = 2 * R + 1 := by
    let reassociate : (Σ i : Fin 6, Fin (m i) × Fin (profileOrbitDegree i)) ≃
        (Σ b : (Σ i : Fin 6, Fin (m i)), Fin (profileOrbitDegree b.1)) :=
      ⟨fun ⟨i, j, x⟩ => ⟨⟨i, j⟩, x⟩, fun ⟨⟨i, j⟩, x⟩ => ⟨i, j, x⟩,
        fun _ => rfl, fun _ => rfl⟩
    simpa only [Nat.card_sigma, Nat.card_prod, Nat.card_fin] using
      Nat.card_congr (reassociate.trans (chart m enumerate))
  have hsum : m 4 + m 5 = 1 := hodd
  let mark := decide (m 4 = 1)
  let raw : OrbitProfile := ((((m 0, m 1), m 2), m 3), mark)
  have hfour : m 4 = mark.toNat := by
    dsimp only [mark]
    by_cases h : m 4 = 1 <;> simp [h]
    omega
  have hfive : m 5 = 1-mark.toNat := by omega
  have hraw : raw ∈ profileFiber R true := by
    apply mem_profileFiber.mpr
    refine ⟨fun _ => rfl, ?_⟩
    simp [Fin.sum_univ_succ, profileOrbitDegree] at hcard
    simp [raw, profileRank, lightDegree]
    omega
  let p : ↥(profileFiber R true) := ⟨raw, hraw⟩
  have hmult (i : Fin 6) : profileMultiplicity true p.val i = m i := by
    fin_cases i <;> simp [p, raw, profileMultiplicity,hfour,hfive]
  let e (i : Fin 6) : Fin (profileMultiplicity true p.val i) ≃ F i :=
    (finCongr (hmult i)).trans (enumerate i)
  let label := chart (profileMultiplicity true p.val) e
  have hcharts (b : ProfileBlock true p.val) :
      IsOrbitChart H (profileBlock b.1).group (fun x => label ⟨b, x⟩) :=
    hlocal' b.1 (e b.1 b.2)
  obtain ⟨J, hJ, heq⟩ := exists_profileProduct_of_charts H p label hcharts
  exact ⟨p, label, J, hJ, heq⟩

/-- The literal actions on every orbit supply a native even critical profile. -/
theorem hasRealizedCriticalProfile_of_oddOrbitCharts {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (hn : Odd n) (hH : HasOddCriticalOrbitCharts H) :
    HasRealizedCriticalProfile n H := by
  obtain ⟨R, hR⟩ := hn
  have hn : n = 2*R+1 := by omega
  clear hR
  cases hn
  rw [hasRealizedCriticalProfile_iff_raw]
  obtain ⟨p,label,J,hJ,hReal⟩ := exists_odd_profileProductChart H hH
  let F (r : ℕ) (ε : Bool) :=
    ∃ (he : 2*r+ε.toNat = 2*R+1) (s : ↥(profileFiber r ε))
      (u : (Σ i : ProfileBlock ε s.val, Fin (profileOrbitDegree i.1)) ≃ Fin (2*r+ε.toNat))
      (K : Subgroup (ProfileActionProduct s)), HasFullProfileProductProjections s K ∧
        subgroupDegreeEquiv he (K.map (profileProductChartHom s u)) = H
  have hf : F R true := ⟨rfl,p,label,J,hJ,hReal⟩
  have hR' : (2*R+1)/2 = R := by omega
  have hpar : decide ((2*R+1)%2=1) = true := by simp
  have h := show F ((2*R+1)/2) (decide ((2*R+1)%2=1)) from by rw [hR',hpar]; exact hf
  obtain ⟨_,s,u,K,hK,h⟩ := h
  exact ⟨s,u,K,hK,h⟩

end Erdos1162

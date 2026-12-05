module

public import Erdos1162.CriticalProfileRawChart
public import Erdos1162.EvenCriticalOrbitRecognition
public import Erdos1162.EvenCriticalPhysicalCount
import Mathlib.Tactic.Positivity

/-!
# Polynomial tail for even critical orbit charts

A subgroup of even degree whose orbits all carry even critical charts has a realized critical
profile (`hasRealizedCriticalProfile_of_evenOrbitCharts`). Hence for every `k` there is `K` such
that, for all large even `n`, the subgroups of `S_n` with such charts outside the image of the
canonical configuration embedding have family ratio at most `K/(n+1)^k`
(`even_noncanonical_orbit_profile_polynomial`).
-/

@[expose] public section

open Equiv Filter

namespace Erdos1162

/-- The literal actions on every orbit supply a native even critical profile. -/
theorem hasRealizedCriticalProfile_of_evenOrbitCharts {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (hn : Even n) (hH : HasEvenCriticalOrbitCharts H) :
    HasRealizedCriticalProfile n H := by
  obtain ⟨R, hR⟩ := hn
  have hn : n = 2*R := by omega
  clear hR
  cases hn
  rw [hasRealizedCriticalProfile_iff_raw]
  obtain ⟨p,label,J,hJ,hReal⟩ := exists_even_profileProductChart H hH
  let F (r : ℕ) (ε : Bool) :=
    ∃ (he : 2*r+ε.toNat = 2*R) (s : ↥(profileFiber r ε))
      (u : (Σ i : ProfileBlock ε s.val, Fin (profileOrbitDegree i.1)) ≃ Fin (2*r+ε.toNat))
      (K : Subgroup (ProfileActionProduct s)), HasFullProfileProductProjections s K ∧
        subgroupDegreeEquiv he (K.map (profileProductChartHom s u)) = H
  have hf : F R false := ⟨rfl,p,label,J,hJ,hReal⟩
  have hR' : (2*R)/2 = R := by omega
  have hpar : decide ((2*R)%2=1) = false := by simp
  have h := show F ((2*R)/2) (decide ((2*R)%2=1)) from by rw [hR',hpar]; exact hf
  obtain ⟨_,s,u,K,hK,h⟩ := h
  exact ⟨s,u,K,hK,h⟩

/-- The even critical family specified on actual orbits satisfies every fixed
polynomial bound outside the canonical configuration embedding. -/
theorem even_noncanonical_orbit_profile_polynomial (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => HasEvenCriticalOrbitCharts H ∧
        H ∉ Set.range (configurationEmbedding n)) ≤ K/((n+1:ℕ):ℝ)^k := by
  obtain ⟨K,hK,h⟩ := even_noncanonical_realized_profile_polynomial k
  refine ⟨K,hK, ?_⟩
  filter_upwards [h] with n h
  intro hn
  apply le_trans ?_ (h hn)
  rw [subgroupFamilyRatio, subgroupFamilyRatio]
  apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
  let f (H : {H : Subgroup (Perm (Fin n)) // HasEvenCriticalOrbitCharts H ∧
      H ∉ Set.range (configurationEmbedding n)}) :
      {H : Subgroup (Perm (Fin n)) // HasRealizedCriticalProfile n H ∧
        H ∉ Set.range (configurationEmbedding n)} :=
    ⟨H.val, hasRealizedCriticalProfile_of_evenOrbitCharts H.val hn H.property.1, H.property.2⟩
  exact_mod_cast Nat.card_le_card_of_injective f
    (fun _ _ he => Subtype.ext (congrArg (fun v => v.val) he))

end Erdos1162

/-- info: 'Erdos1162.even_noncanonical_orbit_profile_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.even_noncanonical_orbit_profile_polynomial

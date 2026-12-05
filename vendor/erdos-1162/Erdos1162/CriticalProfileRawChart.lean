module

public import Erdos1162.CriticalProfileChartNormalization

/-!
# Critical profiles from arbitrary labelled charts

`HasRawCriticalProfile n H` requires some labelled chart and some subgroup of the profile action
product that projects onto every block group and realizes `H` under that chart.
`hasRealizedCriticalProfile_iff_raw` identifies this condition with realization using the chosen
chart representative of a layout.
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- Membership described by any labelled chart of the original full product. -/
def HasRawCriticalProfile (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (p : ↥(profileFiber (n/2) (decide (n%2=1))))
    (label : (Σ i : ProfileBlock (decide (n%2=1)) p.val, Fin (profileOrbitDegree i.1)) ≃
      Fin (2 * (n/2) + (decide (n%2=1)).toNat))
    (J : Subgroup (ProfileActionProduct p)), HasFullProfileProductProjections p J ∧
      subgroupDegreeEquiv (degree_from_rank_parity n) (J.map (profileProductChartHom p label)) = H

/-- Taking one representative of every layout preserves the actual critical
subgroup family. -/
theorem hasRealizedCriticalProfile_iff_raw (n : ℕ) (H : Subgroup (Perm (Fin n))) :
    HasRealizedCriticalProfile n H ↔ HasRawCriticalProfile n H := by
  constructor
  · rintro ⟨p,l,J,hJ,rfl⟩
    exact ⟨p,profilePointLabel p l,J,hJ,rfl⟩
  · rintro ⟨p,label,J,hJ,hH⟩
    obtain ⟨l,K,hK,he⟩ := exists_normalized_profileProductChart p label J hJ
    exact ⟨p,l,K,hK,(congrArg (subgroupDegreeEquiv (degree_from_rank_parity n)) he).trans hH⟩

end Erdos1162

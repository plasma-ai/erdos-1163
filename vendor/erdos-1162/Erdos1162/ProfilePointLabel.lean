module

public import Erdos1162.LabelledProfiles

/-!
# Point charts for profile layouts

For an admissible profile of rank `R` and parity `ε`, `profilePositionsLabel` numbers its point
positions by `Fin (2 * R + ε.toNat)`. The chart `profilePointLabel` uses the chosen layout
representative to send each point of each local orbit to its numbered label, as expressed by
`profilePointLabel_apply`.
-/

@[expose] public section

namespace Erdos1162

variable {R : ℕ} {ε : Bool}

/-- The numbered points on which the profile's independent labellings are compared. -/
noncomputable def profilePositionsLabel (p : ↥(profileFiber R ε)) :
    OrbitPositions (profileMultiplicity ε p.val) profileOrbitDegree ≃ Fin (2 * R + ε.toNat) := by
  apply Finite.equivFinOfCardEq
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin]
  obtain ⟨⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩, hp⟩ := p
  obtain ⟨hs, hR⟩ := mem_profileFiber.mp hp
  cases ε <;> cases s <;>
    simp_all [Fin.sum_univ_succ, profileMultiplicity, profileOrbitDegree, profileRank, lightDegree] <;>
    omega

/-- A chart identifies the disjoint union of the local point sets with the
numbered points. A fixed representative is chosen for each layout. -/
noncomputable def profilePointLabel (p : ↥(profileFiber R ε)) (l : ProfileLayout ε p.val) :
    (Σ j : (Σ i : Fin 6, Fin (profileMultiplicity ε p.val i)), Fin (profileOrbitDegree j.1)) ≃
      Fin (2 * R + ε.toNat) :=
  let flatten :
      (Σ j : (Σ i : Fin 6, Fin (profileMultiplicity ε p.val i)), Fin (profileOrbitDegree j.1)) ≃
        OrbitPositions (profileMultiplicity ε p.val) profileOrbitDegree :=
    ⟨fun ⟨⟨i, j⟩, x⟩ => ⟨i, j, x⟩, fun ⟨i, j, x⟩ => ⟨⟨i, j⟩, x⟩,
      fun _ => rfl, fun _ => rfl⟩
  (flatten.trans l.out).trans (profilePositionsLabel p)

theorem profilePointLabel_apply (p : ↥(profileFiber R ε)) (l : ProfileLayout ε p.val)
    (i : Fin 6) (j : Fin (profileMultiplicity ε p.val i)) (x : Fin (profileOrbitDegree i)) :
    profilePointLabel p l ⟨⟨i, j⟩, x⟩ = profilePositionsLabel p (l.out ⟨i, j, x⟩) := rfl

end Erdos1162

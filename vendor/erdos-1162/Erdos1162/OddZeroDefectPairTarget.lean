module

public import Erdos1162.OddZeroDefectSingletonRow

/-!
# Binary error target from an exterior and one pair

`nativeBoundedBinaryError_of_exterior_and_pair` shows that a 2-group `K` whose labels are covered by
a copy of the exterior action `J` of `H` and one full pair satisfies `NativeBoundedBinaryError W K`,
provided `H` has orbit cutoff `W > 2`, no fixed point among the exterior labels, and an exterior
point outside every even critical action.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- Keep the original exterior action and add one full pair. The cutoff
and the uncovered moving orbit are retained by the resulting binary action. -/
theorem nativeBoundedBinaryError_of_exterior_and_pair {n m b W : ℕ}
    {H : Subgroup (Perm (Fin n))} {K : Subgroup (Perm (Fin m))}
    {J : Subgroup (Perm (Fin b))} {u : Fin b ↪ Fin n} {v : Fin b ↪ Fin m}
    {a : Fin 2 ↪ Fin m} (hu : InducesLocalAction H u J) (hv : InducesLocalAction K v J)
    (ha : InducesLocalAction K a (symmetricBlock 2))
    (hcover : ∀ y : Fin m, y ∈ Set.range v ∨ y ∈ Set.range a)
    (hbin : IsPGroup 2 K) (hcut : HasOrbitCutoff W H) (hW : 2 < W)
    (hfixed : ∀ x : Fin b, Nat.card (orbit H (u x)) ≠ 1)
    (hbad : ∃ x : Fin b, ¬ HasEvenCriticalOrbitAt H (u x)) :
    NativeBoundedBinaryError W K := by
  have hext (x : Fin b) : Nat.card (orbit K (v x)) = Nat.card (orbit H (u x)) :=
    Nat.card_congr ((hv.actualOrbitEquiv x).symm.trans (hu.actualOrbitEquiv x))
  let : IsPretransitive (symmetricBlock 2) (Fin 2) := ⟨symmetricBlock_transitive 2⟩
  have hpair (y : Fin 2) : Nat.card (orbit K (a y)) = 2 := by
    have he := Nat.card_congr (ha.actualOrbitEquiv y)
    rw [orbit_eq_univ,Nat.card_univ,Nat.card_fin] at he
    exact he.symm
  have hKcut : HasOrbitCutoff W K := by
    intro y
    rcases hcover y with ⟨x,rfl⟩ | ⟨i,rfl⟩
    · rw [hext]
      exact hcut (u x)
    · rw [hpair]
      exact hW
  have hmoves (y : Fin m) : ∃ g : K, g.val y ≠ y := by
    by_contra! hfix
    let : Fintype (orbit K y) := Fintype.ofFinite _
    have hf : y ∈ fixedPoints K (Fin m) := mem_fixedPoints.mpr hfix
    have hcard : Fintype.card (orbit K y) = 1 :=
      (mem_fixedPoints_iff_card_orbit_eq_one (M := K) (a := y)).mp hf
    rw [← Nat.card_eq_fintype_card] at hcard
    rcases hcover y with ⟨x,rfl⟩ | ⟨i,rfl⟩
    · rw [hext] at hcard
      exact hfixed x hcard
    · rw [hpair] at hcard
      omega
  refine ⟨hKcut,⟨hbin,hmoves⟩,?_⟩
  intro hK
  obtain ⟨x,hx⟩ := hbad
  exact hx ((hu.evenCriticalOrbitAt_iff x).mpr ((hv.evenCriticalOrbitAt_iff x).mp (hK (v x))))

end Erdos1162

module

public import Erdos1162.ConfigurationCoordinates
import Mathlib.Logic.Equiv.Prod

/-!
# Quotient chart for even critical profiles

For an even profile of rank `R`, `EvenQuadraticBlock` consists of its dihedral and eight-point
blocks, and `EvenFreeBlock` consists of the remaining blocks. The number of quadratic blocks is the
sum of the dihedral and eight-point orbit counts (`card_evenQuadraticBlock`), and the three-point
class is absent (`evenProfileBlock_ne_four`). The linear equivalence `evenCriticalQuotientChart`
splits `(ℤ/2)^R` into the free and quadratic block coordinates.
-/

@[expose] public section

namespace Erdos1162

variable {R : ℕ}

/-- The dihedral and eight-point blocks of an even profile. -/
abbrev EvenQuadraticBlock (p : ↥(profileFiber R false)) :=
  {i : ProfileBlock false p.val // i.1 = 0 ∨ i.1 = 3}

/-- The blocks outside the dihedral and eight-point classes. -/
abbrev EvenFreeBlock (p : ↥(profileFiber R false)) :=
  {i : ProfileBlock false p.val // ¬ (i.1 = 0 ∨ i.1 = 3)}

/-- There are as many quadratic blocks as dihedral and eight-point orbits. -/
theorem card_evenQuadraticBlock (p : ↥(profileFiber R false)) :
    Nat.card (EvenQuadraticBlock p) = p.val.1.1.1.1 + p.val.1.2 := by
  classical
  let S := Finset.univ.filter (fun i : Fin 6 => i = 0 ∨ i = 3)
  have hS : S = {0, 3} := by
    ext i
    simp [S]
  calc
    _ = ∑ i : {i : Fin 6 // i = 0 ∨ i = 3}, profileMultiplicity false p.val i.val := by
      rw [Nat.card_congr (Equiv.subtypeSigmaEquiv
        (fun i : Fin 6 => Fin (profileMultiplicity false p.val i))
        (fun i => i = 0 ∨ i = 3)), Nat.card_sigma]
      simp only [Nat.card_fin]
    _ = ∑ i ∈ S, profileMultiplicity false p.val i :=
      (Finset.sum_subtype S (fun i => by simp [S]) (profileMultiplicity false p.val)).symm
    _ = _ := by
      rw [hS, Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({3} : Finset (Fin 6))),
        Finset.sum_singleton]
      rfl

/-- An even profile has no three-point marker. -/
theorem evenProfile_marker_eq_false (p : ↥(profileFiber R false)) : p.val.2 = false := by
  have hp := (mem_profileFiber.mp p.property).1
  cases hs : p.val.2 <;> simp_all

@[simp] theorem profileMultiplicity_even_four (p : ↥(profileFiber R false)) :
    profileMultiplicity false p.val 4 = 0 := by
  change p.val.2.toNat = 0
  simp only [evenProfile_marker_eq_false p, Bool.toNat_false]

/-- No actual block of an even profile has the three-point class index. -/
theorem evenProfileBlock_ne_four (p : ↥(profileFiber R false))
    (i : ProfileBlock false p.val) : i.1 ≠ 4 := by
  rintro h
  obtain ⟨a, j⟩ := i
  change a = 4 at h
  subst a
  exact Fin.elim0 (Fin.cast (profileMultiplicity_even_four p) j)

/-- Split the native quotient coordinates into free and quadratic blocks. -/
noncomputable def evenCriticalQuotientChart (p : ↥(profileFiber R false)) :
    (Fin R → ZMod 2) ≃ₗ[ZMod 2]
      ((∀ i : EvenFreeBlock p, Fin (profileOrbitRank i.val.1) → ZMod 2) ×
        (∀ i : EvenQuadraticBlock p, Fin (profileOrbitRank i.val.1) → ZMod 2)) :=
  (configurationCoordinates p).trans
    { toEquiv := (Equiv.piEquivPiSubtypeProd
        (fun i : ProfileBlock false p.val => i.1 = 0 ∨ i.1 = 3)
        (fun i => Fin (profileOrbitRank i.1) → ZMod 2)).trans (Equiv.prodComm _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem evenCriticalQuotientChart_fst_apply (p : ↥(profileFiber R false))
    (x : Fin R → ZMod 2) (i : EvenFreeBlock p) :
    (evenCriticalQuotientChart p x).1 i = configurationCoordinates p x i.val := rfl

@[simp] theorem evenCriticalQuotientChart_snd_apply (p : ↥(profileFiber R false))
    (x : Fin R → ZMod 2) (i : EvenQuadraticBlock p) :
    (evenCriticalQuotientChart p x).2 i = configurationCoordinates p x i.val := rfl

end Erdos1162

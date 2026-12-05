module

public import Erdos1162.QuartetTranslationDual
import Mathlib.RepresentationTheory.Stabilizer

/-!
# Fixed-point-free cubic core of order three

Let `U` be transitive with a minimal four-point block. If the cubic core of its pairing-compressed
wreath image has order three, `quartet_cubic_core_fixedFree_of_card_three` gives an element of the
core whose only fixed vector in the product of the local binary translation duals over all blocks is
zero.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

/-- A generator of the three-element cubic core has no nonzero fixed vector
on the product of the local translation duals. -/
theorem quartet_cubic_core_fixedFree_of_card_three
    (hcard : Nat.card (quartetCubicCore (quartetPairingWreath U hB hsize)
      (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype) = 3) :
    let ρ := quartetPairingWreath U hB hsize
    let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
    ∃ g : quartetCubicCore ρ f, ∀ z : blockSystem U B → Module.Dual (ZMod 2) QuartetBinaryPlane,
      wreathCoordinateRepresentation ρ (Representation.dual (quartetPairingRepresentation.comp f)) g.val z = z →
        z = 0 := by
  let ρ := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := quartetCubicCore ρ f
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let τ := Representation.dual (quartetPairingRepresentation.comp f)
  have hN : N ≠ ⊥ := by
    intro h
    change Nat.card N = 3 at hcard
    rw [h, Subgroup.card_bot] at hcard
    omega
  let : IsCyclic N := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N)
  change ∃ g : N, ∀ z : blockSystem U B → D, wreathCoordinateRepresentation ρ τ g.val z = z → z = 0
  refine ⟨g, fun z hz => ?_⟩
  funext i
  let σ : Representation (ZMod 2) N D := τ.comp (quartetCubicCoordinate ρ f i)
  have hfix : σ g (z i) = z i := by
    have h := congrFun hz i
    change τ ((ρ g.val).left i) (z ((ρ g.val).right⁻¹ • i)) = z i at h
    rw [quartet_cubic_core_top ρ f g, inv_one, one_smul] at h
    exact h
  have hall (a : N) : σ a (z i) = z i :=
    Representation.mem_stabilizer.mp (Subgroup.zpowers_le.mpr hfix (hg a))
  by_contra hzi
  obtain ⟨v, _, hv⟩ := quartetPairingWreath_cubic_dual_orbit U hB hsize i hN
  have horbit (t : D) (ht : t ≠ 0) : ∃ a : N, σ a v = t := hv t ht
  obtain ⟨a, ha⟩ := horbit (z i) hzi
  have hvz : v = z i :=
    (σ.inv_self_apply a v).symm.trans ((congrArg (σ a⁻¹) ha).trans (hall a⁻¹))
  have hone (t : D) (ht : t ≠ 0) : t = z i := by
    obtain ⟨b, hb⟩ := horbit t ht
    rw [← hb, hvz, hall]
  let l₀ : D := LinearMap.proj (0 : Fin 2)
  let l₁ : D := LinearMap.proj (1 : Fin 2)
  have h₀ : l₀ ≠ 0 := by
    intro he
    have h := LinearMap.congr_fun he (fun _ => 1)
    simp [l₀] at h
  have h₁ : l₁ ≠ 0 := by
    intro he
    have h := LinearMap.congr_fun he (fun _ => 1)
    simp [l₁] at h
  have h := LinearMap.congr_fun ((hone l₀ h₀).trans (hone l₁ h₁).symm)
    (fun j : Fin 2 => if j = 0 then 1 else 0)
  simp [l₀, l₁] at h

/-- info: 'Erdos1162.quartet_cubic_core_fixedFree_of_card_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_cubic_core_fixedFree_of_card_three

end Erdos1162

module

public import Erdos1162.QuartetPairingRepresentation
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Order-three actions on the quartet translation plane

A faithful action of a group of order three on the binary translation plane is transitive on its
three nonzero dual vectors (`quartet_binary_dual_orbit_of_card_three`). For `L ≤ S₃` with `3 ∣ |L|`,
the kernel of the sign on `L` has order three (`quartet_pairing_sign_kernel_card_three`), so it has
a single orbit on the nonzero dual translation characters of the pairing representation
(`quartet_pairing_cubic_dual_orbit`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- A faithful order-three action on the binary translation plane is transitive
on the three nonzero dual vectors. -/
theorem quartet_binary_dual_orbit_of_card_three {G : Type} [Group G] [Finite G]
    (ρ : Representation (ZMod 2) G QuartetBinaryPlane) (hG : Nat.card G = 3)
    (hρ : Function.Injective ρ) :
    ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane, v ≠ 0 ∧
      ∀ w : Module.Dual (ZMod 2) QuartetBinaryPlane, w ≠ 0 → ∃ g : G, ρ.dual g v = w := by
  classical
  have hdual : Function.Injective ρ.dual := by
    intro g h hg
    have he : ρ g⁻¹ = ρ h⁻¹ := by
      apply LinearMap.ext
      intro v
      funext i
      exact LinearMap.congr_fun (LinearMap.congr_fun hg (LinearMap.proj i)) v
    exact inv_injective (hρ he)
  let V := Module.Dual (ZMod 2) QuartetBinaryPlane
  let X := {v : V // v ≠ 0}
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Fintype V := Fintype.ofFinite _
  let : MulAction G X := {
    smul := fun g v => ⟨ρ.dual g v.val, by
      intro h
      apply v.property
      have hh := congrArg (ρ.dual g⁻¹) h
      change (ρ.dual g⁻¹ * ρ.dual g) v.val = 0 at hh
      rw [← map_mul, inv_mul_cancel, map_one] at hh
      exact hh⟩
    one_smul := fun v => Subtype.ext (by
      change ρ.dual 1 v.val = v.val
      rw [map_one]
      rfl)
    mul_smul := fun g h v => Subtype.ext (by
      change ρ.dual (g*h) v.val = ρ.dual g (ρ.dual h v.val)
      rw [map_mul]
      rfl) }
  have hX : Nat.card X = 3 := by
    change Nat.card {v : V // ¬ v = 0} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]
    change 2^Module.finrank (ZMod 2) (Module.Dual (ZMod 2) QuartetBinaryPlane) - _ = 3
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun, Fintype.card_subtype_eq]
    decide
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨x,hx⟩ : ∃ x : X, g • x ≠ x := by
    by_contra h
    apply hg
    apply hdual
    apply LinearMap.ext
    intro v
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero]
    · have hh : g • (⟨v,hv⟩ : X) = ⟨v,hv⟩ := not_ne_iff.mp fun hz => h ⟨⟨v,hv⟩,hz⟩
      rw [map_one]
      exact congrArg Subtype.val hh
  let O := orbit G x
  let x₀ : O := ⟨x,mem_orbit_self x⟩
  let x₁ : O := ⟨g • x,⟨g,rfl⟩⟩
  let : Nontrivial O := ⟨⟨x₁,x₀,fun h => hx (congrArg Subtype.val h)⟩⟩
  have hdvd : Nat.card O ∣ 3 := by
    have h := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
    rw [Nat.card_prod, hG] at h
    exact ⟨_,h.symm⟩
  have hcard : Nat.card O = 3 := ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left
    (Nat.ne_of_gt Finite.one_lt_card)
  let : Fintype O := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  have hs : Function.Surjective (Subtype.val : O → X) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hX]⟩).2
  refine ⟨x.val,x.property,fun w hw => ?_⟩
  obtain ⟨y,hy⟩ := hs ⟨w,hw⟩
  have hm : (⟨w,hw⟩ : X) ∈ orbit G x := hy ▸ y.property
  obtain ⟨a,ha⟩ := mem_orbit_iff.mp hm
  exact ⟨a,congrArg Subtype.val ha⟩

/-- A subgroup of the pairing permutations whose order is divisible by three
has an actual sign kernel of order three. -/
theorem quartet_pairing_sign_kernel_card_three (L : Subgroup (Perm (Fin 3)))
    (hL : 3 ∣ Nat.card L) : Nat.card (Equiv.Perm.sign.comp L.subtype).ker = 3 := by
  let σ := Equiv.Perm.sign.comp L.subtype
  let f : σ.ker →* alternatingGroup (Fin 3) :=
    (L.subtype.comp σ.ker.subtype).codRestrict _ (fun g => g.property)
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : alternatingGroup (Fin 3) => z.val) h))
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hd := Subgroup.card_dvd_of_injective f hf
  rw [hA] at hd
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
  · exfalso
    have hQ := σ.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange σ).toEquiv, h, mul_one] at hQ
    have hZ : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
    have hh := σ.range.card_subgroup_dvd_card
    rw [hZ, ← hQ] at hh
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (hL.trans hh)
  · exact h

/-- The actual sign kernel has one orbit on the nonzero dual translation
characters of the pairing representation. -/
theorem quartet_pairing_cubic_dual_orbit (L : Subgroup (Perm (Fin 3))) (hL : 3 ∣ Nat.card L) :
    let N := (Equiv.Perm.sign.comp L.subtype).ker
    let ρ := quartetPairingRepresentation.comp (L.subtype.comp N.subtype)
    ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane, v ≠ 0 ∧
      ∀ w : Module.Dual (ZMod 2) QuartetBinaryPlane, w ≠ 0 →
        ∃ g : N, (Representation.dual ρ) g v = w :=
  quartet_binary_dual_orbit_of_card_three _ (quartet_pairing_sign_kernel_card_three L hL)
    (quartetPairingRepresentation_injective.comp
      (Subtype.val_injective.comp Subtype.val_injective))

/-- info: 'Erdos1162.quartet_pairing_cubic_dual_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_pairing_cubic_dual_orbit

end Erdos1162

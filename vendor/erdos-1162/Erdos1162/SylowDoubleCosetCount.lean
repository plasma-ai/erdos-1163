module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Sylow

/-! Counting double cosets `H \ G / P` for a Sylow subgroup `P`.

Double cosets of `H` and `P` correspond to `P`-orbits on `G ⧸ H`. When `q ^ e`
divides the index of `H`, every such orbit of a Sylow `q`-subgroup has size
divisible by `q ^ e`, so there are at most `[G : H] / q ^ e` double cosets. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

variable {G : Type*}
variable [Group G]

/-- A finite group has finitely many double cosets. -/
theorem finite_doubleCoset_quotient [Finite G] (H P : Subgroup G) :
    Finite (DoubleCoset.Quotient (H : Set G) (P : Set G)) :=
  Quotient.finite _

/-- Two inverted cosets lie in one `P`-orbit exactly when the elements lie in
one double coset. -/
theorem orbit_mk_inv_eq_iff (H P : Subgroup G) (x y : G) :
    (Quotient.mk'' ((x⁻¹ : G) : G ⧸ H) : MulAction.orbitRel.Quotient P (G ⧸ H)) =
        Quotient.mk'' ((y⁻¹ : G) : G ⧸ H) ↔
      DoubleCoset.mk H P x = DoubleCoset.mk H P y := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨p, hp⟩
    rw [Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hp
    refine ⟨y * (p : G)⁻¹ * x⁻¹, ?_, p, p.property, by group⟩
    simpa [mul_assoc] using hp
  · rintro ⟨h, hh, p, hp, rfl⟩
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
    simpa [mul_assoc] using hh

/-- Double cosets `H x P` are in bijection with the `P`-orbits on `G ⧸ H`,
sending `H x P` to the orbit of `x⁻¹ H`. -/
noncomputable def doubleCosetQuotientEquivOrbits (H P : Subgroup G) :
    DoubleCoset.Quotient (H : Set G) (P : Set G) ≃ MulAction.orbitRel.Quotient P (G ⧸ H) :=
  let toOrbit : DoubleCoset.Quotient (H : Set G) (P : Set G) →
      MulAction.orbitRel.Quotient P (G ⧸ H) :=
    Quotient.lift (fun x : G => Quotient.mk'' ((x⁻¹ : G) : G ⧸ H))
      (fun x y hxy => (orbit_mk_inv_eq_iff H P x y).mpr (Quotient.sound hxy))
  Equiv.ofBijective toOrbit <| by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h x => ?_
      induction b using Quotient.inductionOn with | h y => ?_
      exact (orbit_mk_inv_eq_iff H P x y).mp hab
    · intro ω
      induction ω using Quotient.inductionOn with | h c => ?_
      induction c using QuotientGroup.induction_on with | H g => ?_
      refine ⟨DoubleCoset.mk H P g⁻¹, ?_⟩
      change Quotient.mk'' ((g⁻¹⁻¹ : G) : G ⧸ H) = _
      rw [inv_inv]

@[simp] theorem doubleCosetQuotientEquivOrbits_mk (H P : Subgroup G) (x : G) :
    doubleCosetQuotientEquivOrbits H P (DoubleCoset.mk H P x) =
      Quotient.mk'' ((x⁻¹ : G) : G ⧸ H) :=
  rfl

variable [Finite G] {q : ℕ} [Fact q.Prime]

/-- In a transitive action, every orbit of a Sylow `q`-subgroup has size
divisible by the `q`-powers that divide the number of points. -/
theorem primePow_dvd_card_orbit_sylow {X : Type*} [MulAction G X] [Finite X]
    [MulAction.IsPretransitive G X] (P : Sylow q G) (x : X) {e : ℕ}
    (hdvd : q ^ e ∣ Nat.card X) : q ^ e ∣ Nat.card (MulAction.orbit P x) := by
  set SP := MulAction.stabilizer (P : Subgroup G) x
  set SG := MulAction.stabilizer G x
  obtain ⟨s, hs⟩ := (P.isPGroup'.to_subgroup SP).exists_card_eq
  have hSPindex : SP.index = Nat.card (MulAction.orbit P x) := by
    rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
  have hSGindex : SG.index = Nat.card X := MulAction.index_stabilizer_of_transitive G x
  have hmap_le : SP.map (P : Subgroup G).subtype ≤ SG := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  have hs_dvd : q ^ s ∣ Nat.card SG := by
    rw [← hs, ← Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective]
    exact Subgroup.card_dvd_of_le hmap_le
  have hG : q ^ (e + s) ∣ Nat.card G := by
    rw [← SG.index_mul_card, hSGindex, pow_add]
    exact mul_dvd_mul hdvd hs_dvd
  have hP := P.pow_dvd_card_of_pow_dvd_card hG
  rw [← SP.index_mul_card, hSPindex, hs, pow_add] at hP
  exact Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : q.Prime).pos s) hP

/-- At most `[G : H] / q ^ e` double cosets `H \ G / P` when `q ^ e` divides
the index of `H`. -/
theorem natCard_doubleCoset_mul_pow_le_index (H : Subgroup G) (P : Sylow q G) {e : ℕ}
    (hdvd : q ^ e ∣ H.index) :
    Nat.card (DoubleCoset.Quotient (H : Set G) ((P : Subgroup G) : Set G)) * q ^ e ≤
      H.index := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient P (G ⧸ H)) := Fintype.ofFinite _
  rw [Nat.card_congr (doubleCosetQuotientEquivOrbits H P)]
  have hsum : H.index = ∑ ω : MulAction.orbitRel.Quotient P (G ⧸ H),
      Nat.card (MulAction.orbit P ω.out) := by
    rw [Subgroup.index, Nat.card_congr (MulAction.selfEquivSigmaOrbits P (G ⧸ H)),
      Nat.card_sigma]
  have hterm (ω : MulAction.orbitRel.Quotient P (G ⧸ H)) :
      q ^ e ≤ Nat.card (MulAction.orbit P ω.out) := by
    have : Nonempty (MulAction.orbit P ω.out) := ⟨⟨ω.out, MulAction.mem_orbit_self _⟩⟩
    exact Nat.le_of_dvd Nat.card_pos (primePow_dvd_card_orbit_sylow P ω.out hdvd)
  rw [hsum, Nat.card_eq_fintype_card, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ω _ => hterm ω

end Erdos1162

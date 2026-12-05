module

public import Erdos1162.MinimalBlock
public import Erdos1162.QuartetCubicCoefficient
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Group

/-!
# Cubic core of a wreath image with pairing components

For `ρ : A → W(D,Q,I)` and `f : D → S₃`, `quartetCubicCore ρ f` consists of elements with top
component equal to the identity of `Q` and all local images under `f` even. If both maps are
injective, the core is a `3`-group. Conjugation transports its coordinates along the block action,
and when that action is transitive and the core is nontrivial, each coordinate image has order three
and acts transitively on the nonzero local dual vectors.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

open WreathProduct

section Wreath

variable {A D Q I : Type} [Group A] [Group D] [Group Q] [MulAction Q I]
  (ρ : A →* WreathProduct D Q I) (f : D →* Perm (Fin 3))

/-- The actual block kernel with even local pairing permutations. -/
abbrev quartetCubicCore : Subgroup A := ((WreathProduct.map (Equiv.Perm.sign.comp f)).comp ρ).ker

theorem quartet_cubic_core_top (n : quartetCubicCore ρ f) : (ρ n.val).right = 1 :=
  (mem_ker_map_comp.mp n.property).1

/-- One coordinate of the original cubic core, inside the literal local group. -/
def quartetCubicCoordinate (i : I) : quartetCubicCore ρ f →* D :=
  (Equiv.Perm.sign.comp f).ker.subtype.comp (WreathProduct.kernelCoordinate ρ _ i)

private def quartetCubicPermutation (i : I) : quartetCubicCore ρ f →* alternatingGroup (Fin 3) :=
  (f.comp (quartetCubicCoordinate ρ f i)).codRestrict _ (fun n =>
    (WreathProduct.kernelCoordinate ρ (Equiv.Perm.sign.comp f) i n).property)

private theorem quartet_card_alt_three : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

/-- The actual cubic core is a three-group when the local pairing map is faithful. -/
theorem quartet_cubic_core_isPGroup (hρ : Function.Injective ρ) (hf : Function.Injective f) :
    IsPGroup 3 (quartetCubicCore ρ f) := by
  intro n
  refine ⟨1,?_⟩
  rw [pow_one]
  apply pi_kernelCoordinate_injective hρ (Equiv.Perm.sign.comp f)
  funext i
  apply Subtype.ext
  change quartetCubicCoordinate ρ f i (n^3) = quartetCubicCoordinate ρ f i 1
  rw [map_pow, map_one]
  apply hf
  have h := congrArg (fun g : alternatingGroup (Fin 3) => g.val)
    (pow_card_eq_one' (x := quartetCubicPermutation ρ f i n))
  rw [quartet_card_alt_three] at h
  change (f (quartetCubicCoordinate ρ f i n))^3 = 1 at h
  simpa only [map_pow, map_one] using h

/-- On the cubic core, conjugation transports a literal local coordinate
along the actual action on blocks. -/
theorem quartetCubicCoordinate_conj (a : A) (n : quartetCubicCore ρ f) (i : I) :
    quartetCubicCoordinate ρ f ((ρ a).right • i) (MulAut.conjNormal a n) =
      (ρ a).left ((ρ a).right • i) * quartetCubicCoordinate ρ f i n *
        ((ρ a).left ((ρ a).right • i))⁻¹ := by
  change (ρ (a*n.val*a⁻¹)).left ((ρ a).right • i) = _
  simp only [map_mul, map_inv, mul_left_apply, SemidirectProduct.mul_right, inv_left_apply,
    quartet_cubic_core_top ρ f n, mul_one, inv_smul_smul]
  rfl

/-- A nontrivial actual cubic core has a literal order-three image at every
block of a transitive block action. -/
theorem quartet_cubic_coordinate_card (hρ : Function.Injective ρ) (hf : Function.Injective f)
    (htrans : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hN : quartetCubicCore ρ f ≠ ⊥) (i : I) :
    Nat.card (quartetCubicCoordinate ρ f i).range = 3 := by
  let c := quartetCubicCoordinate ρ f i
  let j : c.range →* alternatingGroup (Fin 3) :=
    (f.comp c.range.subtype).codRestrict _ (fun y => by
      obtain ⟨n,hn⟩ := y.property
      change Equiv.Perm.sign (f y.val) = 1
      rw [← hn]
      exact (quartetCubicPermutation ρ f i n).property)
  have hj : Function.Injective j := fun _ _ h => Subtype.ext
    (hf (congrArg (fun d : alternatingGroup (Fin 3) => d.val) h))
  have hd := Subgroup.card_dvd_of_injective j hj
  rw [quartet_card_alt_three] at hd
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
  · exfalso
    apply hN
    apply bot_unique
    intro n hn
    have he : (⟨n,hn⟩ : quartetCubicCore ρ f) = 1 := by
      apply pi_kernelCoordinate_injective hρ (Equiv.Perm.sign.comp f)
      funext k
      apply Subtype.ext
      obtain ⟨a,ha⟩ := htrans k i
      let n' : quartetCubicCore ρ f := MulAut.conjNormal a ⟨n,hn⟩
      let : Subsingleton c.range := (Nat.card_eq_one_iff_unique.mp h).1
      have hh : c n' = 1 := congrArg Subtype.val (Subsingleton.elim (c.rangeRestrict n') 1)
      have hmove := quartetCubicCoordinate_conj ρ f a ⟨n,hn⟩ k
      rw [ha] at hmove
      change c n' = (ρ a).left i * quartetCubicCoordinate ρ f k ⟨n,hn⟩ * ((ρ a).left i)⁻¹ at hmove
      rw [hh] at hmove
      change quartetCubicCoordinate ρ f k ⟨n,hn⟩ = quartetCubicCoordinate ρ f k 1
      rw [map_one]
      have hfix := congrArg (fun u => ((ρ a).left i)⁻¹*u*(ρ a).left i) hmove.symm
      convert hfix using 1 <;> group
    exact congrArg Subtype.val he
  · exact h

/-- The whole cubic core supplies a local dual orbit vector at the chosen
block whenever it is nontrivial. -/
theorem quartet_cubic_core_local_dual_orbit (hρ : Function.Injective ρ) (hf : Function.Injective f)
    (htrans : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hN : quartetCubicCore ρ f ≠ ⊥) (i : I) :
    ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane, v ≠ 0 ∧
      ∀ w : Module.Dual (ZMod 2) QuartetBinaryPlane, w ≠ 0 →
        ∃ n : quartetCubicCore ρ f,
          quartetPairingRepresentation.dual (f (quartetCubicCoordinate ρ f i n)) v = w := by
  let : Finite D := Finite.of_injective f hf
  let c := quartetCubicCoordinate ρ f i
  let σ := quartetPairingRepresentation.comp (f.comp c.range.subtype)
  have hσ : Function.Injective σ := quartetPairingRepresentation_injective.comp
    (hf.comp Subtype.val_injective)
  obtain ⟨v,hv,hall⟩ := quartet_binary_dual_orbit_of_card_three σ
    (quartet_cubic_coordinate_card ρ f hρ hf htrans hN i) hσ
  refine ⟨v,hv,fun w hw => ?_⟩
  obtain ⟨z,hz⟩ := hall w hw
  obtain ⟨n,hn⟩ := z.property
  refine ⟨n,?_⟩
  rw [show quartetCubicCoordinate ρ f i n = z.val from hn]
  rw [Representation.dual_apply] at hz ⊢
  change (Module.Dual.transpose (quartetPairingRepresentation (f (z⁻¹ : c.range).val))) v = w at hz
  rw [Subgroup.coe_inv, map_inv] at hz
  exact hz

end Wreath

/-- info: 'Erdos1162.quartet_cubic_core_local_dual_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_cubic_core_local_dual_orbit

end Erdos1162

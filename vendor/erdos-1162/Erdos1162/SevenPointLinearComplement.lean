module

public import Erdos1162.PrimitiveAffineComplement
public import Erdos1162.SevenPointGroupDichotomy
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.NormNum

/-!
# Point stabilizers of affine actions on eight points

For a primitive faithful action with an elementary abelian normal `2`-subgroup `N` of rank three on
whose nontrivial elements the point stabilizer acts transitively,
`affine_eight_complement_dichotomy_of_transitivity` shows that the point stabilizer is nonabelian
simple or has a normal subgroup of order seven with quotient of order dividing three. The proof
passes through the faithful linear action on the seven nonzero vectors of `𝔽₂³`.
-/

@[expose] public section

set_option autoImplicit false

open MulAction
open scoped IsMulCommutative

namespace Erdos1162

/-- A faithful three-dimensional binary representation with a transitive
action on its seven nonzero vectors has the order-seven dichotomy. -/
private theorem binary_linear_three_complement_dichotomy {D V : Type} [Group D]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hdim : Module.finrank (ZMod 2) V = 3)
    (f : D →* (V ≃ₗ[ZMod 2] V)) (hf : Function.Injective f)
    (htrans : ∀ a b : V, a ≠ 0 → b ≠ 0 → ∃ d : D, f d a = b) :
    (IsSimpleGroup D ∧ ¬ IsMulCommutative D) ∨
      ∃ P : Subgroup D, ∃ _ : P.Normal, Nat.card P = 7 ∧ Nat.card (D ⧸ P) ∣ 3 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := V ≃ₗ[ZMod 2] V
  let X := {v : V // v ≠ 0}
  let : Fintype V := Fintype.ofFinite _
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite L := Finite.of_injective (fun e : L => (e : V → V)) DFunLike.coe_injective
  let : Finite D := Finite.of_injective _ hf
  let : MulAction L X :=
    { smul := fun e v => ⟨e v.val,fun h => v.property ((e.map_eq_zero_iff).mp h)⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let : FaithfulSMul L X := ⟨fun {e g} h => by
    apply LinearEquiv.ext
    intro v
    by_cases hv : v = 0
    · rw [hv,map_zero,map_zero]
    · exact congrArg Subtype.val (h ⟨v,hv⟩)⟩
  let b := Module.finBasisOfFinrankEq (ZMod 2) V hdim
  let eL := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) V).symm.trans
    (Units.mapEquiv (algEquivMatrix b).toMulEquiv)
  have hL : Nat.card L = 168 := by
    rw [Nat.card_congr eL.toEquiv]
    change Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168
    rw [Matrix.card_GL_field 3,ZMod.card]
    norm_num [Fin.prod_univ_succ]
  have hX : Nat.card X = 7 := by
    have hV : Nat.card V = 8 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hdim]
      decide
    rw [Nat.card_eq_fintype_card,show Fintype.card X = Fintype.card V - 1 from by
      simp only [X,Fintype.card_subtype_compl,Fintype.card_subtype_eq],
      ← Nat.card_eq_fintype_card,hV]
  let H := f.range
  let e : D ≃* H := MonoidHom.ofInjective hf
  let : IsPretransitive H X := ⟨fun a b => by
    obtain ⟨d,hd⟩ := htrans a.val b.val a.property b.property
    exact ⟨e d,Subtype.ext hd⟩⟩
  rcases seven_point_group_dichotomy hX hL H with ⟨hsimple,hnc⟩ | ⟨P,hP,hcard,hquot⟩
  · left
    refine ⟨e.isSimpleGroup_congr.mpr hsimple,fun hc => hnc (isMulCommutative_iff.mpr ?_)⟩
    intro a b
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    simpa only [map_mul] using congrArg e (isMulCommutative_iff.mp hc x y)
  · right
    let : P.Normal := hP
    let R := P.comap e.toMonoidHom
    have hR : Nat.card R = 7 := by
      rw [show R = P.map e.symm.toMonoidHom from Subgroup.comap_equiv_eq_map_symm e P,
        Subgroup.card_map_of_injective e.symm.injective,hcard]
    let : R.Normal := inferInstance
    have hD := R.card_eq_card_quotient_mul_card_subgroup
    have hH := P.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr e.toEquiv,hR] at hD
    rw [hcard] at hH
    have he : Nat.card (D ⧸ R) = Nat.card (H ⧸ P) :=
      Nat.mul_right_cancel (by decide : 0 < 7) (hD.symm.trans hH)
    exact ⟨R,inferInstance,hR,he.symm ▸ hquot⟩

/-- The actual point stabilizer is nonabelian simple or has a normal
seven-subgroup with quotient of order dividing three. -/
theorem affine_eight_complement_dichotomy_of_transitivity {G X : Type} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hpow : ∀ y : N, y^2 = 1)
    (hdim : letI := zmodModule hpow; Module.finrank (ZMod 2) (Additive N) = 3)
    (htrans : ∀ a b : N, a ≠ 1 → b ≠ 1 →
      ∃ d : stabilizer G x, primitive_affine_complement_action x N d a = b) :
    (IsSimpleGroup (stabilizer G x) ∧ ¬ IsMulCommutative (stabilizer G x)) ∨
      ∃ P : Subgroup (stabilizer G x), ∃ _ : P.Normal,
        Nat.card P = 7 ∧ Nat.card (stabilizer G x ⧸ P) ∣ 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := zmodModule hpow
  let : Finite (Additive N) := inferInstanceAs (Finite N)
  let A (u : MulAut N) : Additive N ≃ₗ[ZMod 2] Additive N :=
    { u.toAdditive with
      map_smul' := fun r v => (u.toMonoidHom.toAdditive.toZModLinearMap 2).map_smul r v }
  let F : MulAut N →* (Additive N ≃ₗ[ZMod 2] Additive N) :=
    { toFun := A
      map_one' := by ext; rfl
      map_mul' := fun _ _ => by ext; rfl }
  have hF : Function.Injective F := by
    intro u v h
    apply MulEquiv.ext
    intro n
    exact Additive.ofMul.injective (DFunLike.congr_fun h (Additive.ofMul n))
  let f := F.comp (primitive_affine_complement_action x N)
  have hf : Function.Injective f := hF.comp (primitive_affine_complement_action_injective hP x N hne)
  apply binary_linear_three_complement_dichotomy hdim f hf
  intro a b ha hb
  obtain ⟨d,hd⟩ := htrans a.toMul b.toMul ha hb
  exact ⟨d,congrArg Additive.ofMul hd⟩

end Erdos1162

/-- info: 'Erdos1162.affine_eight_complement_dichotomy_of_transitivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.affine_eight_complement_dichotomy_of_transitivity

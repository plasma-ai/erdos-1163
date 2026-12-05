module

public import Erdos1162.PrimitiveCommutativeMinimalNormal
public import Erdos1162.TernaryPlaneProjectiveAction
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.NormNum

/-!
# Projective quotient of primitive affine groups of degree nine

For a faithful primitive action on a nonempty set, `primitive_commutative_normal_centralizer_eq`
shows that a nontrivial abelian normal subgroup `N` is its own centralizer. If `N` is minimal
normal, `primitive_commutative_minimal_normal_le_nontrivial_normal` places it in every nontrivial
normal subgroup. For such `N` in a primitive `U ≤ S₉`, `primitive_nine_translation_plane` identifies
`N` with the ternary plane, and `primitive_nine_affine_projective_quotient` gives a surjection from
`U/N` onto a subgroup of `S₄` with central kernel of order at most two.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

/-- A regular commutative normal subgroup in a faithful primitive action
is its own centralizer. -/
theorem primitive_commutative_normal_centralizer_eq
    {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥) : Subgroup.centralizer (N : Set G) = N := by
  let e := primitive_commutative_normal_eval_equiv hP x N hne
  apply le_antisymm
  · intro g hg
    let v := e.symm (g • x)
    have hv : (v : G) • x = g • x := e.apply_symm_apply _
    have he : (v : G) = g := by
      apply eq_of_smul_eq_smul (α := X)
      intro y
      obtain ⟨z,rfl⟩ := e.surjective y
      change (v : G) • ((z : G) • x) = g • ((z : G) • x)
      have hzv : (v : G) * (z : G) = (z : G) * (v : G) :=
        congrArg Subtype.val (mul_comm' v z)
      have hzg := Subgroup.mem_centralizer_iff.mp hg z.val z.property
      rw [← mul_smul,← mul_smul,hzv,← hzg,mul_smul,mul_smul,hv]
    exact he ▸ v.property
  · intro g hg
    exact Subgroup.mem_centralizer_iff.mpr (fun z hz =>
      congrArg Subtype.val (mul_comm' (⟨z,hz⟩ : N) ⟨g,hg⟩))

/-- Every nontrivial normal subgroup contains the regular commutative
minimal normal subgroup of a faithful primitive action. -/
theorem primitive_commutative_minimal_normal_le_nontrivial_normal
    {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (M : Subgroup G) [M.Normal] (hM : M ≠ ⊥) : N ≤ M := by
  rcases hmin (M ⊓ N) inferInstance inf_le_right with h | h
  · have hb : ⁅M,N⁆ = ⊥ := le_bot_iff.mp (h ▸ Subgroup.commutator_le_inf M N)
    have hc := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hb
    rw [primitive_commutative_normal_centralizer_eq hP x N hne] at hc
    exact (hM ((inf_of_le_left hc).symm.trans h)).elim
  · exact h ▸ inf_le_left

/-- A commutative minimal normal subgroup in primitive degree nine is
the actual elementary ternary translation plane. -/
theorem primitive_nine_translation_plane
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    Nonempty (N ≃* Multiplicative TernaryPlane) := by
  let e := primitive_commutative_normal_eval_equiv hU (0 : Fin 9) N hne
  have hN : Nat.card N = 9 := (Nat.card_congr e).trans (Nat.card_fin _)
  obtain ⟨p,hp,hd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  rw [hN, show (9 : ℕ) = 3^2 by decide] at hd
  have hp3 := (Nat.Prime.dvd_of_dvd_pow hp hd)
  have he : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 |>.resolve_left hp.ne_one
  subst p
  let : Module (ZMod 3) (Additive N) := subgroupZModModule N hpow
  let : Fintype (Additive N) := Fintype.ofFinite _
  have hDim := Module.card_eq_pow_finrank (K := ZMod 3) (V := Additive N)
  have hA : Fintype.card (Additive N) = 3^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hN
  rw [hA,ZMod.card] at hDim
  have hDim' : Module.finrank (ZMod 3) (Additive N) = 2 := le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hDim.ge)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hDim.le)
  let c := (Module.finBasisOfFinrankEq (ZMod 3) (Additive N) hDim').equivFun
  exact ⟨c.toAddEquiv.toMultiplicative⟩

/-- The actual quotient by the translation plane maps onto four projective
directions with a central kernel of order at most two. -/
theorem primitive_nine_affine_projective_quotient
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ (P : Subgroup (Perm (Fin 4))) (π : (U ⧸ N) →* P), Function.Surjective π ∧
      π.ker ≤ Subgroup.center (U ⧸ N) ∧ Nat.card π.ker ≤ 2 := by
  obtain ⟨e⟩ := primitive_nine_translation_plane U hU N hne hmin
  let f := MulAut.conjNormal (H := N)
  have hk : f.ker = N := by
    apply Eq.trans _ (primitive_commutative_normal_centralizer_eq hU (0 : Fin 9) N hne)
    ext g
    constructor
    · intro hg
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have he := congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨y,hy⟩ : N))
      change g * y * g⁻¹ = y at he
      have hh := congrArg (fun z : U => z*g) he
      simpa [mul_assoc] using hh.symm
    · intro hg
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro y
      apply Subtype.ext
      change g * y.val * g⁻¹ = y.val
      rw [← Subgroup.mem_centralizer_iff.mp hg y.val y.property]
      simp [mul_assoc]
  let m := QuotientGroup.lift N f hk.ge
  have hm := (QuotientGroup.injective_lift_iff N f hk.ge).mpr hk.symm
  let a := (MulAut.congr e).trans (MulAutMultiplicative TernaryPlane)
  let j := a.toMonoidHom.comp m
  have hj : Function.Injective j := a.injective.comp hm
  let q := ternaryPlaneProjectiveAction.comp j
  refine ⟨q.range,q.rangeRestrict,q.rangeRestrict_surjective,?_,?_⟩
  · intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hj
    rw [map_mul,map_mul]
    have hz := ternaryPlaneProjectiveAction_kernel.1 (show j x ∈ ternaryPlaneProjectiveAction.ker by
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    exact Subgroup.mem_center_iff.mp hz (j y)
  · let g (x : q.rangeRestrict.ker) : ternaryPlaneProjectiveAction.ker :=
      ⟨j x.val,congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)⟩
    have hg : Function.Injective g := fun x y h => Subtype.ext (hj (congrArg Subtype.val h))
    exact (Nat.card_le_card_of_injective g hg).trans ternaryPlaneProjectiveAction_kernel.2

/-- info: 'Erdos1162.primitive_nine_affine_projective_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nine_affine_projective_quotient

end Erdos1162

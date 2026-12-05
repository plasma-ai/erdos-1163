module

public import Erdos1162.PrimitiveAffineComplement
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.NormNum

/-!
# Orders of primitive binary affine groups

In a faithful primitive action of degree `2^d` with an abelian minimal normal subgroup,
`primitive_binary_affine_translation_dimension` identifies the translation group as elementary
abelian of dimension `d`, and the point stabilizer embeds in its linear automorphism group.
Accordingly, `primitive_binary_affine_card_dvd_linear_order` shows that `|G|` divides
`2^d ∏_{i<d} (2^d - 2^i)`. In degrees 32 and 64 respectively, `|G|` divides `2^15 · 3² · 5 · 7 · 31`
and `2^21 · 3^4 · 5 · 7² · 31`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

/-- In a primitive affine action of binary-power degree, the translation
subgroup has exponent dividing two and dimension given by that power. -/
theorem primitive_binary_affine_translation_dimension {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    {d : ℕ} (hX : Nat.card X = 2^d) :
    ∃ hpow : ∀ y : N, y^2 = 1, letI := zmodModule hpow;
      Module.finrank (ZMod 2) (Additive N) = d := by
  obtain ⟨p,hp,hdvd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace hpow : ∀ y : N, y^p = 1 := fun y => Subtype.ext (by simpa using hpow y y.2)
  have hN : Nat.card N = 2^d :=
    (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hne)).trans hX
  rw [hN] at hdvd
  have h2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  subst p
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hpow,?_⟩
  let := zmodModule hpow
  have hdeg := primitive_affine_degree_eq_prime_pow_finrank hP x N hne hpow
  rw [hX] at hdeg
  exact Nat.pow_right_injective (by decide : 1 < 2) hdeg.symm

/-- The stabilizer of an original point embeds in the general linear group
on the coordinates of its translation space. -/
theorem primitive_affine_stabilizer_linear_chart {G X : Type} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    {p d : ℕ} [Fact p.Prime] (hpow : ∀ y : N, y^p = 1)
    (hdim : letI := zmodModule hpow; Module.finrank (ZMod p) (Additive N) = d) :
    ∃ f : stabilizer G x →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)), Function.Injective f := by
  let := zmodModule hpow
  let : Finite (Additive N) := inferInstanceAs (Finite N)
  let : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  let c := (Module.finBasisOfFinrankEq (ZMod p) (Additive N) hdim).equivFun
  let A (u : MulAut N) : Additive N ≃ₗ[ZMod p] Additive N :=
    { u.toAdditive with
      map_smul' := fun r v => (u.toMonoidHom.toAdditive.toZModLinearMap p).map_smul r v }
  let B (u : MulAut N) : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p) :=
    (c.symm.trans (A u)).trans c
  let f : MulAut N →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) :=
    { toFun := B
      map_one' := by
        apply LinearEquiv.ext
        intro v
        change c (c.symm v) = v
        exact c.apply_symm_apply v
      map_mul' := by
        intro u v
        apply LinearEquiv.ext
        intro z
        change c ((A u) ((A v) (c.symm z))) = c ((A u) (c.symm (c ((A v) (c.symm z)))))
        rw [c.symm_apply_apply] }
  have hf : Function.Injective f := by
    intro u v h
    apply MulEquiv.ext
    intro n
    have hn := DFunLike.congr_fun h (c (Additive.ofMul n))
    change c ((A u) (c.symm (c (Additive.ofMul n)))) = c ((A v) (c.symm (c (Additive.ofMul n)))) at hn
    rw [c.symm_apply_apply] at hn
    exact Additive.ofMul.injective (c.injective hn)
  exact ⟨f.comp (primitive_affine_complement_action x N),
    hf.comp (primitive_affine_complement_action_injective hP x N hne)⟩

/-- The order of a primitive binary affine group divides the order of the
full affine linear group of its degree. -/
theorem primitive_binary_affine_card_dvd_linear_order {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    {d : ℕ} (hX : Nat.card X = 2^d) : Nat.card G ∣ 2^d * ∏ i : Fin d, (2^d - 2^(i:ℕ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hpow,hdim⟩ := primitive_binary_affine_translation_dimension hP x N hne hmin hX
  obtain ⟨f,hf⟩ := primitive_affine_stabilizer_linear_chart hP x N hne hpow hdim
  let e : Matrix.GeneralLinearGroup (Fin d) (ZMod 2) ≃* ((Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  have hdiv := Subgroup.card_dvd_of_injective (e.symm.toMonoidHom.comp f) (e.symm.injective.comp hf)
  have hlin : Nat.card (stabilizer G x) ∣ ∏ i : Fin d, (2^d - 2^(i:ℕ)) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 2) d,ZMod.card] at hdiv
    exact hdiv
  have hN : Nat.card N = 2^d :=
    (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hne)).trans hX
  have hG := (primitive_affine_isComplement_stabilizer hP x N hne).card_mul_card
  rw [hN] at hG
  rw [← hG]
  exact Nat.mul_dvd_mul_left _ hlin

/-- Prime-power factors of the full affine group on thirty-two points. -/
theorem primitive_affine_thirty_two_card_dvd {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hX : Nat.card X = 32) : Nat.card G ∣ 2^15 * 3^2 * 5 * 7 * 31 := by
  have h := primitive_binary_affine_card_dvd_linear_order hP x N hne hmin (d := 5) hX
  norm_num [Fin.prod_univ_succ] at h ⊢
  exact h

/-- Prime-power factors of the full affine group on sixty-four points. -/
theorem primitive_affine_sixty_four_card_dvd {G X : Type} [Group G] [Finite G] [Finite X]
    [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hX : Nat.card X = 64) : Nat.card G ∣ 2^21 * 3^4 * 5 * 7^2 * 31 := by
  have h := primitive_binary_affine_card_dvd_linear_order hP x N hne hmin (d := 6) hX
  norm_num [Fin.prod_univ_succ] at h ⊢
  exact h

end Erdos1162

/-- info: 'Erdos1162.primitive_binary_affine_card_dvd_linear_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_binary_affine_card_dvd_linear_order

/-- info: 'Erdos1162.primitive_affine_sixty_four_card_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_affine_sixty_four_card_dvd

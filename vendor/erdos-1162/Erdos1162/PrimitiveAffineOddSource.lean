module

public import Erdos1162.AffineFixedSourceCharacters
public import Erdos1162.InversePairComparison
public import Erdos1162.NineAffineProjectiveQuotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Inverse-pair covers and epimorphism bounds for primitive affine groups

For a primitive `U ≤ S_w` of odd degree with a nontrivial abelian normal subgroup `N`,
`primitive_odd_affine_inverse_pair_cover` maps `U ⧸ N` onto a group acting on the `(w-1)/2` inverse
pairs of nonidentity translations, with kernel of order at most two. When `N` is minimal normal,
`primitive_affine_epimorphisms_le_two_pow` bounds the number of epimorphisms from `J ≤ S_b` onto `U`
by `|Aut U| · 2^b`, using rigidity of the common prime character source.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

/-- The quotient by a commutative minimal normal subgroup in odd primitive
degree acts on inverse pairs of nonidentity translations. -/
theorem primitive_odd_affine_inverse_pair_cover {w : ℕ} (hw : Odd w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥) :
    ∃ (P : Subgroup (Perm (Fin ((w-1)/2)))) (π : (U ⧸ N) →* P),
      Function.Surjective π ∧ Nat.card π.ker ≤ 2 := by
  let f := MulAut.conjNormal (H := N)
  have hker : f.ker = N := by
    apply Eq.trans _ (primitive_commutative_normal_centralizer_eq hU x N hne)
    ext g
    constructor
    · intro hg
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have he := congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨y,hy⟩ : N))
      change g*y*g⁻¹ = y at he
      have hh := congrArg (fun z : U => z*g) he
      simpa [mul_assoc] using hh.symm
    · intro hg
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro y
      apply Subtype.ext
      change g*y.val*g⁻¹ = y.val
      rw [←Subgroup.mem_centralizer_iff.mp hg y.val y.property]
      simp [mul_assoc]
  let lift := QuotientGroup.lift N f hker.ge
  have hlift := (QuotientGroup.injective_lift_iff N f hker.ge).mpr hker.symm
  have hNCard := (Nat.card_congr (primitive_commutative_normal_eval_equiv hU x N hne)).trans (Nat.card_fin w)
  have h := InversePairComparison.exists_comparison lift hlift (hNCard.symm ▸ hw)
  rw [hNCard] at h
  obtain ⟨g,hg⟩ := h
  exact ⟨g.range,g.rangeRestrict,g.rangeRestrict_surjective,(MonoidHom.ker_rangeRestrict g).symm ▸ hg⟩

/-- Rigidity of the common prime character source bounds the full affine
epimorphism term by the number of binary words on the original exterior. -/
theorem primitive_affine_epimorphisms_le_two_pow {w b : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (J : Subgroup (Perm (Fin b))) :
    Nat.card {f : J →* U // Function.Surjective f} ≤ Nat.card (U ≃* U)*2^b := by
  obtain ⟨p,hp,_,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  let : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (Additive N) := zmodModule hpow
  obtain ⟨z,hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨χ,hχ⟩ := Module.Projective.exists_dual_ne_zero (ZMod p)
    (show Additive.ofMul z ≠ 0 from hz)
  have hproper (M : Subgroup U) (hM : M.Normal) (hMbot : M ≠ ⊥) : N ≤ M := by
    let : M.Normal := hM
    exact primitive_commutative_minimal_normal_le_nontrivial_normal hU x N hne hmin M hMbot
  have hCent := (primitive_commutative_normal_centralizer_eq hU x N hne).le
  have hc := affine_fixed_source_epimorphisms_le_prime_characters N hne hproper hCent hp J
    χ.toAddMonoidHom.toMultiplicative ⟨z,hχ⟩
  apply hc.trans
  apply Nat.mul_le_mul_left
  calc
    p^(b/p) ≤ (2^p)^(b/p) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^(p*(b/p)) := (pow_mul _ _ _).symm
    _ ≤ 2^b := Nat.pow_le_pow_right (by decide) (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self b p)

/-- info: 'Erdos1162.primitive_odd_affine_inverse_pair_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_odd_affine_inverse_pair_cover

/-- info: 'Erdos1162.primitive_affine_epimorphisms_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_affine_epimorphisms_le_two_pow

end Erdos1162

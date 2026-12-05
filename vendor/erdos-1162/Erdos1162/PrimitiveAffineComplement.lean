module

public import Erdos1162.PrimitiveCommutativeMinimalNormal
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Point stabilizers as complements in primitive affine groups

For a faithful primitive group `G` with a nontrivial abelian normal subgroup `N`, `N` and a point
stabilizer are complements (`primitive_affine_isComplement_stabilizer`), so `G` projects onto the
stabilizer with kernel `N` (`primitive_affine_complement_projection_ker`), and the stabilizer acts
faithfully on `N` by conjugation (`primitive_affine_complement_action_injective`). When `N` has
exponent dividing a prime `p`, the degree is `p` to the dimension of `N` over `ZMod p`
(`primitive_affine_degree_eq_prime_pow_finrank`); also, a group of order at most two is commutative
of exponent dividing two.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

section

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)

include hP hN in
/-- The regular subgroup and the stabilizer of an actual point are exact complements. -/
theorem primitive_affine_isComplement_stabilizer : N.IsComplement' (stabilizer G x) := by
  let e := primitive_commutative_normal_eval_equiv hP x N hN
  apply Subgroup.isComplement'_stabilizer x
  · intro n hn
    exact e.injective (show e n = e 1 by simpa [e] using hn)
  · intro g
    let e' := primitive_commutative_normal_eval_equiv hP (g • x) N hN
    obtain ⟨n,hn⟩ := e'.surjective x
    exact ⟨n,hn⟩

include hP hN in
/-- The affine group projects onto the stabilizer of its original point. -/
noncomputable def primitive_affine_complement_projection : G →* stabilizer G x :=
  SemidirectProduct.rightHom.comp
    (SemidirectProduct.mulEquivSubgroup (primitive_affine_isComplement_stabilizer hP x N hN)).symm.toMonoidHom

theorem primitive_affine_complement_projection_surjective :
    Function.Surjective (primitive_affine_complement_projection hP x N hN) := by
  intro h
  let e := SemidirectProduct.mulEquivSubgroup (primitive_affine_isComplement_stabilizer hP x N hN)
  refine ⟨e (SemidirectProduct.inr h),?_⟩
  change (e.symm (e (SemidirectProduct.inr h))).right = h
  simp only [MulEquiv.symm_apply_apply,SemidirectProduct.right_inr]

/-- The projection kills exactly the original translation subgroup. -/
theorem primitive_affine_complement_projection_ker :
    (primitive_affine_complement_projection hP x N hN).ker = N := by
  let e := SemidirectProduct.mulEquivSubgroup (primitive_affine_isComplement_stabilizer hP x N hN)
  ext g
  constructor
  · intro hg
    let z := e.symm g
    have hr : z.right = 1 := MonoidHom.mem_ker.mp hg
    have hz : z = SemidirectProduct.inl z.left := by
      ext <;> simp [hr]
    have hvalue : g = (z.left : G) := by
      calc
        g = e z := by simp [z]
        _ = e (SemidirectProduct.inl z.left) := congrArg e hz
        _ = (z.left : G) := by simp [e]
    rw [hvalue]
    exact z.left.property
  · intro hg
    let n : N := ⟨g,hg⟩
    have he : e (SemidirectProduct.inl n) = g := by simp [e,n]
    rw [MonoidHom.mem_ker,← he]
    change (e.symm (e (SemidirectProduct.inl n))).right = 1
    simp only [MulEquiv.symm_apply_apply,SemidirectProduct.right_inl]

/-- The point stabilizer acts on the actual translations by conjugation. -/
def primitive_affine_complement_action (x : X) (N : Subgroup G) [N.Normal] :
    stabilizer G x →* MulAut N :=
  (MulAut.conjNormal (H := N)).comp (stabilizer G x).subtype

include hP hN in
/-- The action of the point stabilizer on the actual translations is faithful. -/
theorem primitive_affine_complement_action_injective :
    Function.Injective (primitive_affine_complement_action x N) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨n,hn⟩ := (primitive_commutative_normal_eval_equiv hP x N hN).surjective y
  change (n : G) • x = y at hn
  have hfix : (g : G) • x = x := g.property
  have hconj : (g : G) * (n : G) * (g : G)⁻¹ = n := by
    have h := congrArg Subtype.val (DFunLike.congr_fun hg n)
    exact h
  have hcomm : (g : G) * (n : G) = (n : G) * (g : G) := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (fun z : G => z * (g : G)) hconj
  change (g : G) • y = (1 : G) • y
  rw [← hn,← mul_smul,hcomm,mul_smul,hfix,one_smul]

include hP x hN in
/-- The dimension of the actual translation module recovers the original degree. -/
theorem primitive_affine_degree_eq_prime_pow_finrank [Finite X] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ n : N, n^p = 1) :
    let := zmodModule hpow
    Nat.card X = p ^ Module.finrank (ZMod p) (Additive N) := by
  let := zmodModule hpow
  let e := primitive_commutative_normal_eval_equiv hP x N hN
  let : Fintype X := Fintype.ofFinite X
  let : Fintype (Additive N) := Fintype.ofEquiv X (e.symm.trans Additive.ofMul)
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive N)
  rw [← Nat.card_eq_fintype_card,ZMod.card] at h
  exact (Nat.card_congr (Additive.toMul.trans e)).symm.trans h

end

/-- A finite group of order at most two is commutative of exponent dividing two. -/
theorem commutative_exponent_two_of_card_le_two (E : Type*) [Group E] [Finite E]
    (hE : Nat.card E ≤ 2) : IsMulCommutative E ∧ ∀ x : E, x^2 = 1 := by
  have hsplit : Nat.card E = 1 ∨ Nat.card E = 2 := by
    have hpos : 0 < Nat.card E := Nat.card_pos
    omega
  rcases hsplit with h | h
  · let : Subsingleton E := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨⟨⟨fun a b => Subsingleton.elim (a*b) (b*a)⟩⟩,fun x => Subsingleton.elim (x^2) 1⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨(isCyclic_of_prime_card h).isMulCommutative,fun x => ?_⟩
    rw [← h]
    exact pow_card_eq_one'

end Erdos1162

/-- info: 'Erdos1162.primitive_affine_complement_projection_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_affine_complement_projection_ker

/-- info: 'Erdos1162.primitive_affine_complement_action_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_affine_complement_action_injective

/-- info: 'Erdos1162.primitive_affine_degree_eq_prime_pow_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_affine_degree_eq_prime_pow_finrank

/-- info: 'Erdos1162.commutative_exponent_two_of_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.commutative_exponent_two_of_card_le_two

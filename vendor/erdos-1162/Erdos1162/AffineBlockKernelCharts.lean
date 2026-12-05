module

public import Erdos1162.ImprimitiveEmbedding
public import Erdos1162.NineAffineProjectiveQuotient
public import Erdos1162.InversePairComparison
public import Erdos1162.PrimitiveAffineComplement
public import Mathlib.RepresentationTheory.Basic

/-!
# Abelian normal subgroups of primitive groups and wreath comparators

In a faithful primitive action, a nontrivial abelian normal subgroup is minimal normal. In the
finite case it has exponent `p` at degree `p^d` for prime `p`, and in odd degree the quotient acts
on inverse pairs with kernel of order at most two (`primitive_affine_inverse_pair_compression`). The
conjugation representation descends to the quotient, a transitive wreath top stays transitive after
a local quotient, and faithful base and top actions give a faithful permutation representation of a
group embedded in their wreath product.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

/-- Every nontrivial normal subgroup inside a regular abelian subgroup of a
faithful primitive group has the same transitive action. -/
theorem primitive_commutative_normal_is_minimal {G X : Type} [Group G] [MulAction G X]
    [FaithfulSMul G X] (hG : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] :
    ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
  intro M hM hMN
  by_cases h : M = ⊥
  · exact Or.inl h
  let : IsMulCommutative M := isMulCommutative_iff.mpr (fun a b => by
    apply Subtype.ext
    exact congrArg (fun z : N => z.val) (mul_comm' (⟨a.val,hMN a.property⟩ : N) ⟨b.val,hMN b.property⟩))
  have hN : N ≠ ⊥ := fun he => h (le_bot_iff.mp (he ▸ hMN))
  right
  apply le_antisymm hMN
  intro n hn
  obtain ⟨m,hm⟩ := (primitive_commutative_normal_eval_equiv hG x M h).surjective (n • x)
  have he : (⟨m.val,hMN m.property⟩ : N) = ⟨n,hn⟩ :=
    (primitive_commutative_normal_eval_equiv hG x N hN).injective hm
  have hmval : m.val = n := congrArg Subtype.val he
  exact hmval ▸ m.property

/-- At degree `p^d`, the actual nontrivial abelian normal fibre is elementary
of exponent `p`. -/
theorem primitive_commutative_normal_pow_eq_one_of_prime_power {G X : Type}
    [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X] (hG : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    {p d : ℕ} (hp : p.Prime) (hcard : Nat.card X = p^d) : ∀ a : N, a^p = 1 := by
  obtain ⟨q,hq,hqdvd,hqpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN
    (primitive_commutative_normal_is_minimal hG x N)
  rw [Nat.card_congr (primitive_commutative_normal_eval_equiv hG x N hN),hcard] at hqdvd
  have he := Nat.prime_dvd_prime_iff_eq hq hp |>.mp (hq.dvd_of_dvd_pow hqdvd)
  rw [he] at hqpow
  exact fun a => Subtype.ext (by simpa using hqpow a a.2)

/-- The conjugation action on an elementary normal subgroup descends to
its literal quotient, since that subgroup is abelian. -/
def elementaryNormalQuotientRepresentation {G : Type} [Group G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] {p : ℕ} (hpow : ∀ a : N, a^p = 1) :
    letI := zmodModule hpow
    Representation (ZMod p) (G ⧸ N) (Additive N) := by
  letI := zmodModule hpow
  apply QuotientGroup.lift N (conjRepresentation N p)
  intro a ha
  exact MonoidHom.mem_ker.mpr (conjRepresentation_eq_one_of_mem N p ha)

/-- The chart for the kernel of the quotient map retains its original carrier. -/
theorem elementaryNormalQuotientRepresentation_chart {G : Type} [Group G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] {p : ℕ} (hpow : ∀ a : N, a^p = 1) :
    letI := zmodModule hpow
    let E : (QuotientGroup.mk' N).ker ≃* N := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)
    ∀ a k, Additive.ofMul (E (MulAut.conjNormal a k)) =
      elementaryNormalQuotientRepresentation N hpow (QuotientGroup.mk' N a) (Additive.ofMul (E k)) := by
  dsimp only
  intro a k
  rfl

/-- For odd affine degree, the literal quotient by the translation group
acts on inverse pairs with a kernel of order at most two. -/
theorem primitive_affine_inverse_pair_compression {G X : Type} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] (hG : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hodd : Odd (Nat.card X)) :
    ∃ f : (G ⧸ N) →* Perm (Fin ((Nat.card X-1)/2)), Nat.card f.ker ≤ 2 := by
  let c := MulAut.conjNormal (H := N)
  have hker : c.ker = N := by
    apply Eq.trans _ (primitive_commutative_normal_centralizer_eq hG x N hN)
    ext g
    constructor
    · intro hg
      apply Subgroup.mem_centralizer_iff.mpr
      intro a ha
      have h := congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨a,ha⟩ : N))
      change g*a*g⁻¹ = a at h
      have hh := congrArg (fun z : G => z*g) h
      simpa [mul_assoc] using hh.symm
    · intro hg
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change g*a.val*g⁻¹ = a.val
      rw [← Subgroup.mem_centralizer_iff.mp hg a.val a.property,mul_assoc,mul_inv_cancel,mul_one]
  let e := QuotientGroup.lift N c hker.ge
  have he : Function.Injective e := (QuotientGroup.injective_lift_iff N c hker.ge).mpr hker.symm
  have hcard := Nat.card_congr (primitive_commutative_normal_eval_equiv hG x N hN)
  have h := InversePairComparison.exists_comparison e he (hcard.symm ▸ hodd)
  rwa [hcard] at h

/-- The quotient embedding preserves transitivity on the same block set. -/
theorem wreath_quotient_top_pretransitive {A D Q I L : Type} [Group A] [Group D]
    [Group Q] [MulAction Q I] [Group L] (ρ : A →* WreathProduct D Q I)
    (φ : D →* L) (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j) :
    ∀ i j : I, ∃ a : A ⧸ ((WreathProduct.map φ).comp ρ).ker,
      (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ) a).right • i = j := by
  intro i j
  obtain ⟨a,ha⟩ := hTop i j
  refine ⟨QuotientGroup.mk' _ a,?_⟩
  change (((WreathProduct.map φ).comp ρ) a).right • i = j
  exact ha

/-- An injective action in each block and the faithful original action on
blocks give a faithful comparator on their product. -/
theorem wreath_faithful_comparator {A D Q I : Type} [Group A] [Group D] [Group Q]
    [Fintype I] [Nonempty I] [MulAction Q I] [FaithfulSMul Q I] {v : ℕ} [NeZero v]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (u : D →* Perm (Fin v)) (hu : Function.Injective u) :
    ∃ g : A →* Perm (Fin (v*Fintype.card I)), Function.Injective g := by
  let u' := (WreathProduct.map (Q := Q) (I := I) u).comp ρ
  have hu' : Function.Injective u' := by
    intro a b hab
    apply hρ
    apply SemidirectProduct.ext
    · funext i
      exact hu (congrArg (fun z => z.left i) hab)
    · exact congrArg (fun z => z.right) hab
  exact ⟨(toPermOfNumbering (Perm (Fin v)) Q v (Fintype.equivFin I)).comp u',
    (toPermOfNumbering_injective (B := Perm (Fin v)) (Q := Q) (Nat.pos_of_neZero v)
      (Fintype.equivFin I)).comp hu'⟩

end Erdos1162

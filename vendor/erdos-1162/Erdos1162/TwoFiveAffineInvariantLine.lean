module

public import Erdos1162.WreathCoordinateRepresentation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring

/-!
# Scalar comparators from invariant lines on two blocks of five points

`affineFiveScalarRepresentation` lets the units of `ℤ/5` act on a translation coordinate by
multiplication. For a faithful `ρ : A → (ℤ/5)ˣ ≀_I Q` with `|I| = 2`, `Q` faithful on `I` and
transitive top, a nonzero vector spanning an invariant line of the monomial action gives a faithful
action of `A` on six labels (`two_five_affine_scalar_comparator_of_eigenline`). The same holds for
an invariant line of the coordinate representation, and so for any nonzero proper subrepresentation
(`two_five_affine_scalar_comparator_of_reducible`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

open WreathProduct

variable [Fact (Nat.Prime 5)]

/-- The unit group acts on an affine translation coordinate by its literal
scalar. -/
def affineFiveScalarRepresentation : Representation (ZMod 5) (ZMod 5)ˣ (ZMod 5) where
  toFun u := LinearMap.lsmul (ZMod 5) (ZMod 5) u.val
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

@[simp] theorem affineFiveScalarRepresentation_apply (u : (ZMod 5)ˣ) (x : ZMod 5) :
    affineFiveScalarRepresentation u x = u.val*x := rfl

private theorem affine_five_scalar_top_embedding {Q I : Type*} [Group Q] [Finite I]
    [MulAction Q I] [FaithfulSMul Q I] (hI : Nat.card I = 2) :
    ∃ f : ((ZMod 5)ˣ × Q) →* Perm (Fin 6), Function.Injective f := by
  have hc : Nat.card (ZMod 5)ˣ = 4 := by rw [Nat.card_units,Nat.card_zmod]
  let e : (ZMod 5)ˣ ⊕ I ≃ Fin 6 := Finite.equivFinOfCardEq (by rw [Nat.card_sum,hc,hI])
  let f := (MulAction.toPermHom (ZMod 5)ˣ (ZMod 5)ˣ).prodMap (MulAction.toPermHom Q I)
  refine ⟨e.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom _ _).comp f),?_⟩
  exact e.permCongrHom.injective.comp (Perm.sumCongrHom_injective.comp
    (MulAction.toPerm_injective.prodMap MulAction.toPerm_injective))

/-- A nonzero vector whose span is invariant in the literal monomial action
determines the coordinate scalars from one scalar and the block permutation.
This makes the original two-block scalar action faithful on six labels. -/
theorem two_five_affine_scalar_comparator_of_eigenline
    {A Q I : Type*} [Group A] [Group Q] [Finite I] [MulAction Q I] [FaithfulSMul Q I]
    (ρ : A →* WreathProduct (ZMod 5)ˣ Q I)
    (hρ : Function.Injective ρ)
    (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hI : Nat.card I = 2)
    (v : I → ZMod 5) (hv : v ≠ 0)
    (hspan : ∀ a : A, ∃ c : ZMod 5, ∀ i : I,
      ((ρ a).left i).val * v ((ρ a).right⁻¹ • i) = c*v i) :
    ∃ f : A →* Perm (Fin 6), Function.Injective f := by
  classical
  obtain ⟨i₀,hi₀⟩ : ∃ i : I, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hne (i : I) : v i ≠ 0 := by
    obtain ⟨a,ha⟩ := hTop i₀ i
    obtain ⟨c,hc⟩ := hspan a
    intro hi
    have h := hc i
    rw [← ha,inv_smul_smul,ha,hi,mul_zero] at h
    exact (mul_ne_zero ((ρ a).left i).ne_zero hi₀) h
  let characterValue (a : A) : (ZMod 5)ˣ := (ρ a).left i₀ *
    Units.mk0 (v ((ρ a).right⁻¹ • i₀)) (hne _) * (Units.mk0 (v i₀) hi₀)⁻¹
  have hCharacterValue (a : A) :
      (characterValue a).val*v i₀ = ((ρ a).left i₀).val * v ((ρ a).right⁻¹ • i₀) := by
    simp [characterValue,mul_assoc,hi₀]
  have hCharacter (a : A) (i : I) :
      ((ρ a).left i).val * v ((ρ a).right⁻¹ • i) = (characterValue a).val*v i := by
    obtain ⟨c,hc⟩ := hspan a
    have he : (characterValue a).val = c :=
      mul_right_cancel₀ hi₀ ((hCharacterValue a).trans (hc i₀))
    rw [he]
    exact hc i
  let F := wreathCoordinateRepresentation ρ affineFiveScalarRepresentation
  have hF (a : A) : F a v = (characterValue a).val • v := by
    funext i
    exact hCharacter a i
  let χ : A →* (ZMod 5)ˣ := {
    toFun := characterValue
    map_one' := by
      apply Units.ext
      change (characterValue (1 : A)).val = 1
      apply mul_right_cancel₀ hi₀
      rw [hCharacterValue]
      simp
    map_mul' a b := by
      apply Units.ext
      change (characterValue (a*b)).val = (characterValue a).val*(characterValue b).val
      apply mul_right_cancel₀ hi₀
      have e : (characterValue (a*b)).val • v = ((characterValue a).val*(characterValue b).val) • v := by
        rw [← hF, map_mul, Module.End.mul_apply, hF, map_smul, hF,smul_smul,mul_comm]
      exact congrFun e i₀ }
  let p := χ.prod (wreathTopHom ρ)
  have hp : Function.Injective p := by
    intro a b hab
    have hc : characterValue a = characterValue b := congrArg Prod.fst hab
    have ht : (ρ a).right = (ρ b).right := congrArg Prod.snd hab
    apply hρ
    apply SemidirectProduct.ext
    · funext i
      apply Units.ext
      apply mul_right_cancel₀ (hne ((ρ a).right⁻¹ • i))
      rw [hCharacter a i,ht,hCharacter b i,hc]
    · exact ht
  obtain ⟨f,hf⟩ := affine_five_scalar_top_embedding (Q := Q) hI
  exact ⟨f.comp p,hf.comp hp⟩

/-- The invariant line formulation applies directly to a subrepresentation
of the actual scalar block quotient. -/
theorem two_five_affine_scalar_comparator_of_invariant_line
    {A Q I : Type*} [Group A] [Group Q] [Finite I] [MulAction Q I] [FaithfulSMul Q I]
    (ρ : A →* WreathProduct (ZMod 5)ˣ Q I)
    (hρ : Function.Injective ρ)
    (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hI : Nat.card I = 2)
    (M : Subrepresentation (wreathCoordinateRepresentation ρ affineFiveScalarRepresentation))
    (hM : Module.finrank (ZMod 5) M.toSubmodule = 1) :
    ∃ f : A →* Perm (Fin 6), Function.Injective f := by
  have hne : M.toSubmodule ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hM
    omega
  obtain ⟨v,hvm,hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hM hvm hv
  apply two_five_affine_scalar_comparator_of_eigenline ρ hρ hTop hI v hv
  intro a
  have ha := M.apply_mem_toSubmodule a hvm
  rw [hspan] at ha
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨c,fun i => (congrFun hc i).symm⟩

/-- A nonzero proper subrepresentation in the two affine coordinates is
an invariant line. -/
theorem two_five_affine_scalar_comparator_of_reducible
    {A Q I : Type*} [Group A] [Group Q] [Finite I] [MulAction Q I] [FaithfulSMul Q I]
    (ρ : A →* WreathProduct (ZMod 5)ˣ Q I)
    (hρ : Function.Injective ρ)
    (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hI : Nat.card I = 2)
    (M : Subrepresentation (wreathCoordinateRepresentation ρ affineFiveScalarRepresentation))
    (hM : M.toSubmodule ≠ ⊥) (hM' : M.toSubmodule ≠ ⊤) :
    ∃ f : A →* Perm (Fin 6), Function.Injective f := by
  let : Fintype I := Fintype.ofFinite I
  have hlt := Submodule.finrank_lt hM'
  rw [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card,hI] at hlt
  obtain ⟨v,hv,hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  have hp : 0 < Module.finrank (ZMod 5) M.toSubmodule := by
    apply Module.finrank_pos_iff.mpr
    refine ⟨⟨v,hv⟩,0,?_⟩
    exact fun h => hv₀ (congrArg Subtype.val h)
  exact two_five_affine_scalar_comparator_of_invariant_line ρ hρ hTop hI M (by omega)

end Erdos1162

/-- info: 'Erdos1162.two_five_affine_scalar_comparator_of_invariant_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.two_five_affine_scalar_comparator_of_invariant_line

/-- info: 'Erdos1162.two_five_affine_scalar_comparator_of_reducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.two_five_affine_scalar_comparator_of_reducible

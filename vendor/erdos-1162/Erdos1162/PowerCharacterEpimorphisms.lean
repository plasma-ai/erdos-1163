module

public import Erdos1162.CyclicOrbitDeletion
public import Erdos1162.CenterlessKernelLifting
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Positivity

/-!
# Epimorphism counts from a power character

`epimorphism_card_le_of_power_character` bounds the number of epimorphisms from `J ≤ S_b` onto a
finite group `Q` by `|Aut Q| · 2^((8/15)b)` when `Q` has a self-centralizing normal subgroup `A` of
exponent dividing `p` that contains every `(p+1)`-th power, and a cyclic character of `A` separates
conjugates: only the identity has all its conjugates in the kernel.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped commutatorElement

namespace Erdos1162

local instance finiteTernaryTargetHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private abbrev powerSubgroup (p : ℕ) (G : Type) [Group G] :=
  Subgroup.normalClosure (Set.range (fun x : G => x ^ (p+1)))

private theorem powerSubgroup_map_eq {G Q : Type} [Group G] [Group Q] (p : ℕ)
    (A : Subgroup Q) [A.Normal] (hA : ∀ a : A, a ^ p = 1)
    (hQ : ∀ q : Q, q ^ (p+1) ∈ A) (f : G →* Q) (hf : Function.Surjective f) :
    (powerSubgroup p G).map f = A := by
  apply le_antisymm
  · rw [powerSubgroup, Subgroup.map_normalClosure _ f hf]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    rw [map_pow]
    exact hQ (f x)
  · intro a ha
    obtain ⟨x,rfl⟩ := hf a
    have hp : f x ^ (p+1) = f x := by
      have hp3 : f x ^ p = 1 := congrArg Subtype.val (hA ⟨f x,ha⟩)
      rw [pow_succ, hp3, one_mul]
    exact ⟨x ^ (p+1),Subgroup.subset_normalClosure ⟨x,rfl⟩,(map_pow f x (p+1)).trans hp⟩

private def powerSubgroupRestriction {G Q : Type} [Group G] [Group Q] (p : ℕ)
    (A : Subgroup Q) [A.Normal] (hQ : ∀ q : Q, q ^ (p+1) ∈ A) (f : G →* Q) :
    powerSubgroup p G →* A :=
  (f.comp (powerSubgroup p G).subtype).codRestrict A (by
    intro x
    let hK := (powerSubgroup p G).map f
    have hm : hK ≤ A := by
      dsimp only [hK, powerSubgroup]
      apply (Subgroup.map_normalClosure_le _ _).trans
      exact Subgroup.normalClosure_le_normal (by
        rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
        rw [map_pow]
        exact hQ (f g))
    exact hm ⟨x.val,x.property,rfl⟩)

private theorem epi_ker_le_of_power_character {G Q C : Type} [Group G] [Group Q] [Group C] (p : ℕ)
    (A : Subgroup Q) [A.Normal] (hA : ∀ a : A, a ^ p = 1)
    (hQ : ∀ q : Q, q ^ (p+1) ∈ A)
    (hcentral : Subgroup.centralizer (A : Set Q) ≤ A)
    (χ : A →* C) (hχ : ∀ a : A, (∀ q : Q, χ (MulAut.conjNormal q a) = 1) → a = 1)
    {f g : G →* Q} (hg : Function.Surjective g)
    (he : χ.comp (powerSubgroupRestriction p A hQ f) = χ.comp (powerSubgroupRestriction p A hQ g)) :
    f.ker ≤ g.ker := by
  let F := powerSubgroup p G
  have hFg := powerSubgroup_map_eq p A hA hQ g hg
  have hF : f.ker ⊓ F ≤ g.ker := by
    intro x hx
    let a := powerSubgroupRestriction p A hQ g ⟨x,hx.2⟩
    have ha : a = 1 := by
      apply hχ
      intro q
      obtain ⟨y,rfl⟩ := hg q
      have hxy : y*x*y⁻¹ ∈ F := (inferInstance : F.Normal).conj_mem _ hx.2 y
      have hfxy : powerSubgroupRestriction p A hQ f ⟨y*x*y⁻¹,hxy⟩ = 1 := by
        apply Subtype.ext
        change f (y*x*y⁻¹)=1
        simp [show f x = 1 from hx.1]
      have hgxy : powerSubgroupRestriction p A hQ g ⟨y*x*y⁻¹,hxy⟩ =
          MulAut.conjNormal (g y) a := by
        apply Subtype.ext
        change g (y*x*y⁻¹) = g y*g x*(g y)⁻¹
        simp only [map_mul,map_inv]
      have h := DFunLike.congr_fun he (⟨y*x*y⁻¹,hxy⟩ : F)
      change χ (powerSubgroupRestriction p A hQ f _) = χ (powerSubgroupRestriction p A hQ g _) at h
      rw [hfxy,hgxy,map_one] at h
      exact h.symm
    exact congrArg Subtype.val ha
  intro x hx
  have hAx : g x ∈ A := by
    apply hcentral
    rw [Subgroup.mem_centralizer_iff_commutator_eq_one']
    intro a ha
    obtain ⟨y,hy,rfl⟩ := (show a ∈ F.map g from hFg ▸ ha)
    rw [← map_commutatorElement]
    exact hF (Subgroup.commutator_le_inf f.ker F (Subgroup.commutator_mem_commutator hx hy))
  have hpower : g x ^ (p+1) = 1 := by
    rw [← map_pow]
    exact hF ⟨f.ker.pow_mem hx (p+1),Subgroup.subset_normalClosure ⟨x,rfl⟩⟩
  have hexponent : g x ^ p = 1 := congrArg Subtype.val (hA ⟨g x,hAx⟩)
  rw [pow_succ,hexponent,one_mul] at hpower
  exact hpower

/-- A conjugate-separating cyclic character of the self-centralizing normal subgroup `A`
bounds the number of epimorphisms from `J` onto `Q`. -/
theorem epimorphism_card_le_of_power_character
    {Q C : Type} [Group Q] [Finite Q] [Group C] [Finite C] [IsCyclic C]
    (p : ℕ) (A : Subgroup Q) [A.Normal]
    (hA : ∀ a : A, a ^ p = 1) (hQ : ∀ q : Q, q ^ (p+1) ∈ A)
    (hcentral : Subgroup.centralizer (A : Set Q) ≤ A)
    (χ : A →* C) (hχ : ∀ a : A, (∀ q : Q, χ (MulAut.conjNormal q a) = 1) → a = 1)
    {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    (Nat.card {f : J →* Q // Function.Surjective f} : ℝ) ≤
      Nat.card (Q ≃* Q) * (2:ℝ)^((8/15:ℝ)*b) := by
  classical
  let G := powerSubgroup p J
  let F := G.map J.subtype
  let e : G ≃* F := G.equivMapOfInjective J.subtype Subtype.val_injective
  let label (f : {f : J →* Q // Function.Surjective f}) : G →* C :=
    χ.comp (powerSubgroupRestriction p A hQ f.val)
  have hcount := card_surjective_le_card_mul_card_mulAut label (fun f g he =>
    le_antisymm (epi_ker_le_of_power_character p A hA hQ hcentral χ hχ g.property he)
      (epi_ker_le_of_power_character p A hA hQ hcentral χ hχ f.property he.symm))
  have hlabel : (Nat.card (G →* C) : ℝ) ≤ (2:ℝ)^((8/15:ℝ)*b) := by
    rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
    exact permutation_hom_to_cyclic_le F C
  have hreal : (Nat.card {f : J →* Q // Function.Surjective f} : ℝ) ≤
      Nat.card (Q ≃* Q) * Nat.card (G →* C) := by
    rw [mul_comm]
    exact_mod_cast hcount
  exact hreal.trans (mul_le_mul_of_nonneg_left hlabel (Nat.cast_nonneg _))

end Erdos1162

/-- info: 'Erdos1162.epimorphism_card_le_of_power_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.epimorphism_card_le_of_power_character

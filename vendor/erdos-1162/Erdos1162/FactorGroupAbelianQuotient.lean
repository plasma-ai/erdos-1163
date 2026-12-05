module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Abelian quotients of a factor group.

A quotient of a commutative group is commutative. Let `ψ : G → H` be a surjective homomorphism
with kernel `N`, so that `H` is a factor group of `G`, and let `φ : G → A` be a surjective
homomorphism onto a commutative group, an abelian quotient of `G`. Then `φ` restricts to an
abelian quotient `N → φ(N)` of `N`, and it induces an abelian quotient `H → A ⧸ φ(N)` of `H`.
Since `|A| = |A ⧸ φ(N)| |φ(N)|` by Lagrange's theorem, bounds for the abelian quotients of `N`
and of `H` combine into a bound for the abelian quotients of `G`. -/

public section

namespace Erdos1162

variable {G H A : Type*} [Group G] [Group H] [Group A] [IsMulCommutative A]

/-- A quotient of a commutative group is commutative. -/
instance isMulCommutative_quotient (D : Subgroup A) : IsMulCommutative (A ⧸ D) :=
  IsMulCommutative.of_comm fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm' a b]

/-- **Abelian quotients of a factor group.** Let `ψ : G → H` be surjective and let `φ : G → A`
be surjective onto a commutative group. Then `φ` induces a surjective homomorphism
`χ : H → A ⧸ φ(ker ψ)` with `χ ∘ ψ = q ∘ φ`, where `q : A → A ⧸ φ(ker ψ)` is the quotient map. -/
theorem exists_surjective_comp_eq_mk'_comp (ψ : G →* H) (hψ : Function.Surjective ψ)
    (φ : G →* A) (hφ : Function.Surjective φ) :
    ∃ χ : H →* A ⧸ ψ.ker.map φ, Function.Surjective χ ∧
      χ.comp ψ = (QuotientGroup.mk' (ψ.ker.map φ)).comp φ := by
  -- The kernel of `ψ` is killed by `q ∘ φ`, so `q ∘ φ` factors through `ψ`.
  have hle : ψ.ker ≤ ((QuotientGroup.mk' (ψ.ker.map φ)).comp φ).ker := fun g hg => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact Subgroup.mem_map_of_mem φ hg
  have hχ := ψ.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hψ) ⟨_, hle⟩
  refine ⟨ψ.liftOfSurjective hψ ⟨_, hle⟩, fun x => ?_, hχ⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (ψ.ker.map φ) x
  obtain ⟨g, rfl⟩ := hφ a
  exact ⟨ψ g, DFunLike.congr_fun hχ g⟩

end Erdos1162

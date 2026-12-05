module

public import Erdos1162.CenterlessQuotientEpimorphismCount
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Diagonal character signatures of commutator restrictions

For a surjective lift `f : J → U` of `ψ : J → Q` through `π : U → Q`,
`commutatorRestrictionToDerived` maps `[ker ψ,ker ψ]` into `D = [ker π,ker π]`. Fix a homomorphism
`χ : D → C` and elements `a n` of `J` whose lift images act on `D` by automorphisms `β n`
independent of the lift. If the maps `χ ∘ β n` have trivial common kernel, then composing the
restriction with `χ` determines the entire restriction
(`commutatorRestriction_eq_of_diagonal_signature_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.CenterlessQuotientEpimorphisms

variable {J U Q C : Type*} [Group J] [Group U] [Group Q] [Group C]

/-- The commutator restriction takes values in the derived subgroup of the
target kernel. -/
def commutatorRestrictionToDerived (π : U →* Q) (ψ : J →* Q) (f : Lift π ψ) :
    commutator ψ.ker →* commutator π.ker :=
  (commutatorRestriction π ψ f).codRestrict (commutator π.ker) (fun z => by
    rw [← map_commutator_of_surjective (kernelRestriction_surjective π ψ f)]
    exact ⟨z.val,z.property,rfl⟩)

/-- A character whose common conjugate translates separate the derived
kernel determines the full commutator restriction on a fixed top fibre. -/
theorem commutatorRestriction_eq_of_diagonal_signature_eq
    (π : U →* Q) (ψ : J →* Q) (χ : commutator π.ker →* C)
    {I : Type*} (a : I → J) (β : I → MulAut (commutator π.ker))
    (hmatch : ∀ (f : Lift π ψ) n (z : commutator π.ker),
      ((β n z).val.val : U) = f.val.val (a n)*z.val.val*(f.val.val (a n))⁻¹)
    (hsep : ∀ z : commutator π.ker, (∀ n, χ (β n z) = 1) → z = 1)
    {f g : Lift π ψ}
    (h : χ.comp (commutatorRestrictionToDerived π ψ f) =
        χ.comp (commutatorRestrictionToDerived π ψ g)) :
    commutatorRestriction π ψ f = commutatorRestriction π ψ g := by
  apply MonoidHom.ext
  intro x
  let F := commutatorRestrictionToDerived π ψ f
  let G := commutatorRestrictionToDerived π ψ g
  have hβ (n : I) : χ (β n (F x)) = χ (β n (G x)) := by
    let c : MulAut ψ.ker := MulAut.conjNormal (a n)
    let y : commutator ψ.ker := ⟨c x.val,
      (Subgroup.characteristic_iff_le_comap.mp
        (inferInstance : (commutator ψ.ker).Characteristic) c) x.property⟩
    have hy (f' : Lift π ψ) : commutatorRestrictionToDerived π ψ f' y =
        β n (commutatorRestrictionToDerived π ψ f' x) := by
      apply Subtype.ext
      apply Subtype.ext
      let z := commutatorRestrictionToDerived π ψ f' x
      change f'.val.val (c x.val).val = (β n z).val.val
      rw [show (c x.val).val = a n*x.val.val*(a n)⁻¹ from MulAut.conjNormal_apply (a n) x.val,
        map_mul,map_mul,map_inv]
      exact (hmatch f' n z).symm
    have he := DFunLike.congr_fun h y
    change χ (commutatorRestrictionToDerived π ψ f y) =
      χ (commutatorRestrictionToDerived π ψ g y) at he
    rw [hy f,hy g] at he
    exact he
  have hz : F x * (G x)⁻¹ = 1 := hsep _ (fun n => by
    simp only [map_mul,map_inv,hβ n,mul_inv_cancel])
  exact congrArg (fun z : commutator π.ker => z.val) (mul_inv_eq_one.mp hz)

/-- info: 'Erdos1162.CenterlessQuotientEpimorphisms.commutatorRestriction_eq_of_diagonal_signature_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commutatorRestriction_eq_of_diagonal_signature_eq

end Erdos1162.CenterlessQuotientEpimorphisms

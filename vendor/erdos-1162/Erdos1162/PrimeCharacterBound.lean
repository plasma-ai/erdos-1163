module

public import Erdos1162.PGroupAbelianQuotient
public import Mathlib.Data.ZMod.Basic
import all Erdos1162.JointCharacterBudget

/-!
# Prime characters of permutation groups

`permutation_prime_character_card_le` shows that a subgroup `F ≤ S_b` has at most `p^⌊b/p⌋`
homomorphisms to `ZMod p`, since they all factor through one elementary abelian quotient whose size
is bounded by the permutation degree.
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

local instance finitePrimeCharacter {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- Prime characters of a permutation subgroup share one elementary
abelian quotient and are bounded by its permutation degree. -/
theorem permutation_prime_character_card_le {b p : ℕ} (hp : p.Prime) (F : Subgroup (Perm (Fin b))) :
    Nat.card (F →* Multiplicative (ZMod p)) ≤ p^(b/p) := by
  let : Fact p.Prime := ⟨hp⟩
  let C := Multiplicative (ZMod p)
  let Χ := F →* C
  let eval : F →* (Χ → C) := MonoidHom.pi fun χ => χ
  let A := eval.range
  have hC : Nat.card C = p := by rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
  let : IsCyclic C := isCyclic_of_prime_card hC
  have hA : IsPGroup p A := by
    intro a
    refine ⟨1,Subtype.ext (funext fun χ => ?_)⟩
    change a.val χ^(p^1) = 1
    simpa only [hC,pow_one] using (pow_card_eq_one' (x := a.val χ))
  let coordinate (χ : Χ) : A →* C :=
    { toFun := fun a => a.val χ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hinj : Function.Injective coordinate := by
    intro χ ψ h
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun h (eval.rangeRestrict x)
  have hchars : Nat.card Χ ≤ Nat.card A :=
    (Nat.card_le_card_of_injective coordinate hinj).trans card_hom_to_cyclic_le
  exact hchars.trans (by
    simpa only [Nat.card_fin] using
      card_le_pow_of_surjective_of_isPGroup (Y := Fin b) eval.rangeRestrict
        eval.rangeRestrict_surjective hA)

/-- info: 'Erdos1162.permutation_prime_character_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms permutation_prime_character_card_le

end Erdos1162

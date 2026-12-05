module

public import Erdos1162.PGroupAbelianQuotient
public import Mathlib.GroupTheory.FiniteAbelian.Duality
import all Erdos1162.JointCharacterBudget
import Erdos1162.SylowRestriction
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Group.Hom.Instances

/-!
# Homomorphisms to cyclic groups of order four

`MulZMod4` and `MulZMod4Pow a` denote the cyclic group of order four and its `a`-th power in
multiplicative notation. For `J ≤ S_b`, `card_hom_mulZMod4_le` bounds the number of homomorphisms
from `J` to `MulZMod4` by `2^⌊b/2⌋`. Since every quotient of a finite abelian group embeds in that
group, `card_hom_mulZMod4Pow_quotient_le` bounds the number of homomorphisms from the same `J` to
any quotient of `MulZMod4Pow a` by `(2^⌊b/2⌋)^a`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- Homomorphisms between finite monoids form a finite type. -/
local instance finiteMonoidHomOfFinite {M M' : Type*} [Monoid M] [Monoid M'] [Finite M]
    [Finite M'] : Finite (M →* M') :=
  Finite.of_injective (fun φ : M →* M' => ⇑φ) fun _ _ h => MonoidHom.ext (congrFun h)

/-- The cyclic group of order four, written multiplicatively. -/
abbrev MulZMod4 := Multiplicative (ZMod 4)

/-- A product of `a` cyclic groups of order four, written multiplicatively. -/
abbrev MulZMod4Pow (a : ℕ) := Multiplicative (Fin a → ZMod 4)

theorem natCard_mulZMod4 : Nat.card MulZMod4 = 4 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- A permutation group of degree `b` has at most `2 ^ (b / 2)` homomorphisms
to the cyclic group of order four. -/
theorem card_hom_mulZMod4_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card (J →* MulZMod4) ≤ 2 ^ (b / 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 J) := inferInstance
  have hfour : IsPGroup 2 MulZMod4 := IsPGroup.of_card (n := 2) (by rw [natCard_mulZMod4]; rfl)
  calc Nat.card (J →* MulZMod4)
      ≤ Nat.card ((P : Subgroup J) →* MulZMod4) :=
        Nat.card_le_card_of_injective (fun f : J →* MulZMod4 => f.comp (P : Subgroup J).subtype)
          fun f f' h => eq_of_eqOn_sylow hfour P fun x hx => DFunLike.congr_fun h ⟨x, hx⟩
    _ = Nat.card (Abelianization (P : Subgroup J) →* MulZMod4) :=
        Nat.card_congr Abelianization.lift
    _ ≤ Nat.card (Abelianization (P : Subgroup J)) := card_hom_to_cyclic_le
    _ ≤ 2 ^ (Nat.card (Fin b) / 2) :=
        card_abelianization_le_pow_of_isPGroup (Y := Fin b) P.isPGroup'
    _ = 2 ^ (b / 2) := by rw [Nat.card_fin]

/-- Every quotient of a finite abelian group embeds back into the group. -/
theorem exists_injective_of_surjective_commGroup {A T : Type*}
    [CommGroup A] [Finite A] [CommGroup T] [Finite T] (q : A →* T)
    (hq : Function.Surjective q) : ∃ j : T →* A, Function.Injective j := by
  obtain ⟨eA⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A Circle
  obtain ⟨eT⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity T Circle
  let pull : (T →* Circleˣ) →* (A →* Circleˣ) :=
    { toFun := fun χ => χ.comp q
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hpull : Function.Injective pull := fun _ _ h => (MonoidHom.cancel_right hq).mp h
  exact ⟨eA.toMonoidHom.comp (pull.comp eT.symm.toMonoidHom),
    eA.injective.comp (hpull.comp eT.symm.injective)⟩

/-- Homomorphisms from a permutation group of degree `b` to a quotient of a
product of `a` cyclic groups of order four. -/
theorem card_hom_mulZMod4Pow_quotient_le {b a : ℕ} (J : Subgroup (Perm (Fin b)))
    (N : Subgroup (MulZMod4Pow a)) :
    Nat.card (J →* MulZMod4Pow a ⧸ N) ≤ (2 ^ (b / 2)) ^ a := by
  obtain ⟨j, hj⟩ := exists_injective_of_surjective_commGroup (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)
  let coord (i : Fin a) : MulZMod4Pow a →* MulZMod4 :=
    (Pi.evalAddMonoidHom (fun _ : Fin a => ZMod 4) i).toMultiplicative
  let split (f : J →* MulZMod4Pow a ⧸ N) (i : Fin a) : J →* MulZMod4 :=
    (coord i).comp (j.comp f)
  have hsplit : Function.Injective split := by
    intro f f' hff'
    refine MonoidHom.ext fun x => hj (Multiplicative.toAdd.injective (funext fun i => ?_))
    exact Multiplicative.ofAdd.injective (DFunLike.congr_fun (congrFun hff' i) x)
  calc Nat.card (J →* MulZMod4Pow a ⧸ N)
      ≤ Nat.card (Fin a → (J →* MulZMod4)) := Nat.card_le_card_of_injective split hsplit
    _ = Nat.card (J →* MulZMod4) ^ a := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (2 ^ (b / 2)) ^ a := Nat.pow_le_pow_left (card_hom_mulZMod4_le J) a

end Erdos1162

module

public import Erdos1162.BinaryCharacterAxisEvenRow
public import Erdos1162.BinaryColouringWeight
import Erdos1162.InvariantSubset
import Erdos1162.PairFrameConjugacyWeight
import Mathlib.Tactic

/-! The squared class-number bound for binary permutation groups. -/

@[expose] public section

open Equiv MulAction

namespace Erdos1162

universe u v

private theorem card_conjClasses_eq_of_mulEquiv {G : Type u} {H : Type v}
    [Group G] [Group H] [Finite G] [Finite H] (e : G ≃* H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) :=
  le_antisymm (Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective (f := e.symm.toMonoidHom) e.symm.surjective))
    (Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective (f := e.toMonoidHom) e.surjective))

/-- The class-number inequality for extensions and the binary colouring mass
bound imply that the square of the class number of a binary permutation group
is at most three raised to its degree. -/
theorem card_conjClasses_sq_le_three_pow_of_binary
    (hext : ∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses N) * Nat.card (ConjClasses (G ⧸ N)))
    (hmass : ∀ (X : Type u) [Finite X] (V : Subgroup (Perm X)), IsPGroup 2 V →
      BinaryColouringWeight.mass (fun v : V => v.val) ≤ 3 ^ Nat.card X)
    {X : Type u} [Finite X] (U : Subgroup (Perm X)) (hU : IsPGroup 2 U) :
    Nat.card (ConjClasses U) ^ 2 ≤ 3 ^ Nat.card X := by
  suffices h : ∀ n : ℕ, ∀ (Y : Type u) [Finite Y], Nat.card Y = n →
      ∀ V : Subgroup (Perm Y), IsPGroup 2 V → Nat.card (ConjClasses V) ^ 2 ≤ 3 ^ Nat.card Y by
    exact h _ X rfl U hU
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ hX U hU
    by_cases hsmall : Nat.card X ≤ 1
    · have hperm : Nat.card (Perm X) = 1 := by
        rw [Nat.card_perm]
        exact le_antisymm (Nat.factorial_le hsmall) (Nat.factorial_pos _)
      have hcard : Nat.card (ConjClasses U) ≤ 1 :=
        (Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective).trans
          ((Nat.card_le_card_of_injective U.subtype U.subtype_injective).trans_eq hperm)
      exact (Nat.pow_le_pow_left hcard 2).trans (Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    by_cases htrans : IsPretransitive U X
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let I := ULift.{u} (Fin (Nat.card X / 2))
      have hI : Nat.card I = Nat.card X / 2 := by
        rw [Nat.card_ulift, Nat.card_fin]
      obtain ⟨C, _, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup (not_le.mp hsmall) htrans hU I hI
      have h := (C.card_conjClasses_le_pair_colouring_mass).trans (hmass _ _ hB)
      calc
        Nat.card (ConjClasses U) ^ 2 ≤ (3 ^ Nat.card I) ^ 2 :=
          Nat.pow_le_pow_left h 2
        _ = 3 ^ Nat.card X := by rw [← pow_mul, C.card_eq, Nat.mul_comm]
    · obtain ⟨Y, hY, hcompl⟩ := exists_subMulAction_of_not_isPretransitive htrans
      let : Nonempty Y := hY
      let : Nonempty ↥Yᶜ := hcompl
      let K := restrictionKernel U Y
      let π : K →* Perm ↥Yᶜ := MulAction.toPermHom K ↥Yᶜ
      have hπ : Function.Injective π := MulAction.toPerm_injective
      let e := MonoidHom.ofInjective hπ
      have hK := ih (Nat.card ↥Yᶜ) (hX ▸ card_compl_lt_card_of_nonempty Y) ↥Yᶜ rfl
        π.range ((hU.to_subgroup K).of_surjective e.toMonoidHom e.surjective)
      rw [← card_conjClasses_eq_of_mulEquiv e] at hK
      have hQ := ih (Nat.card Y) (hX ▸ card_lt_card_of_nonempty_compl Y) Y rfl
        (inducedGroup U Y) (hU.of_surjective _ toInducedGroup_surjective)
      rw [← card_conjClasses_eq_of_mulEquiv (quotientRestrictionKernelEquiv U Y)] at hQ
      calc
        Nat.card (ConjClasses U) ^ 2 ≤
            (Nat.card (ConjClasses K) * Nat.card (ConjClasses (U ⧸ K))) ^ 2 :=
          Nat.pow_le_pow_left (hext U K) 2
        _ ≤ 3 ^ Nat.card ↥Yᶜ * 3 ^ Nat.card Y := by
          rw [mul_pow]
          exact Nat.mul_le_mul hK hQ
        _ = 3 ^ Nat.card X := by rw [← pow_add, add_comm, card_add_card_compl Y]

/-- The extension and colouring bounds imply the squared class-number property
for binary permutation groups over the numbered degrees. -/
theorem binaryPermutationClassSquareBound
    (hext : ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses N) * Nat.card (ConjClasses (G ⧸ N)))
    (hmass : ∀ (X : Type) [Finite X] (V : Subgroup (Perm X)), IsPGroup 2 V →
      BinaryColouringWeight.mass (fun v : V => v.val) ≤ 3 ^ Nat.card X) :
    BinaryPermutationClassSquareBound := by
  intro b T hT
  simpa only [Nat.card_fin] using card_conjClasses_sq_le_three_pow_of_binary hext hmass T hT

end Erdos1162

module

public import Erdos1162.CoprimeProductOrbits
public import Erdos1162.NilpotentPrimeParts

/-! Transitive actions of finite nilpotent groups, split at one prime.

A faithful transitive action of `G` on `Y` is matched by the action of `G` on the cosets of a
point stabilizer, which is again faithful and has `|Y|` points. A nontrivial finite nilpotent
group either is a `p`-group for a prime `p` dividing its order, or, by the primary splitting at
such a prime, is isomorphic to a product `P × O` of two nontrivial subgroups of coprime orders.
When `G` is isomorphic to a product `A × B` of groups of coprime orders, a faithful transitive
action of `G` on `Y` gives faithful actions of `A` and `B` on coset spaces whose sizes multiply
to `|Y|`. -/

@[expose] public section

namespace Erdos1162

open MulAction Subgroup

variable {G Y : Type*} [Group G] [MulAction G Y]

/-- For a faithful transitive action of `G` on `Y`, the action of `G` on the cosets of the
stabilizer of a point `y` is faithful. -/
theorem faithfulSMul_quotient_stabilizer [FaithfulSMul G Y] [IsPretransitive G Y] (y : Y) :
    FaithfulSMul G (G ⧸ stabilizer G y) := by
  refine ⟨fun {g₁ g₂} h => eq_of_smul_eq_smul (α := Y) fun z => ?_⟩
  obtain ⟨x, rfl⟩ := exists_smul_eq G y z
  have hx := congrArg (ofQuotientStabilizer G y) (h (QuotientGroup.mk x))
  rwa [ofQuotientStabilizer_smul, ofQuotientStabilizer_smul, ofQuotientStabilizer_mk] at hx

/-- A faithful transitive action of `G` on a nonempty set `Y` is matched by a faithful action of
`G` on a coset space `G ⧸ H` with `|G ⧸ H| = |Y|`, with `Nat.card` as the cardinality. -/
theorem exists_faithfulSMul_quotient_card_eq [FaithfulSMul G Y] [IsPretransitive G Y]
    [Nonempty Y] : ∃ H : Subgroup G, FaithfulSMul G (G ⧸ H) ∧ Nat.card (G ⧸ H) = Nat.card Y := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨stabilizer G y, faithfulSMul_quotient_stabilizer y,
    by rw [← index_eq_card, index_stabilizer_of_transitive]⟩

/-- **Coprime factor actions.** Let `e : G ≃* A × B` identify `G` with a product of groups of
coprime orders, and let `G` act faithfully and transitively on a nonempty set `Y`. Then there are
subgroups `H_A ≤ A` and `H_B ≤ B` such that `A` acts faithfully on `A ⧸ H_A`, `B` acts faithfully
on `B ⧸ H_B`, and `|A ⧸ H_A| |B ⧸ H_B| = |Y|`, with `Nat.card` as the cardinality. -/
theorem exists_faithfulSMul_quotient_of_mulEquiv_prod {A B : Type*} [Group A] [Group B]
    [FaithfulSMul G Y] [IsPretransitive G Y] [Nonempty Y] (e : G ≃* A × B)
    (hAB : (Nat.card A).Coprime (Nat.card B)) :
    ∃ (HA : Subgroup A) (HB : Subgroup B), FaithfulSMul A (A ⧸ HA) ∧
      FaithfulSMul B (B ⧸ HB) ∧ Nat.card (A ⧸ HA) * Nat.card (B ⧸ HB) = Nat.card Y := by
  -- Let `A × B` act on `Y` through `e⁻¹`.
  let : MulAction (A × B) Y := MulAction.compHom Y e.symm.toMonoidHom
  have : FaithfulSMul (A × B) Y :=
    ⟨fun {x₁ x₂} h => e.symm.injective (eq_of_smul_eq_smul (M := G) (α := Y) h)⟩
  have : IsPretransitive (A × B) Y :=
    isPretransitive_compHom (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨(stabilizer (A × B) y).map (MonoidHom.fst A B),
    (stabilizer (A × B) y).map (MonoidHom.snd A B),
    faithfulSMul_quotient_map_fst_of_coprime hAB y,
    faithfulSMul_quotient_map_snd_of_coprime hAB y, ?_⟩
  rw [← index_eq_card, ← index_eq_card]
  exact index_mul_index_eq_card_of_coprime hAB y

variable (G) in
/-- **Prime power or split.** A nontrivial finite nilpotent group `G` either is a `p`-group for a
prime `p` dividing `|G|`, or is isomorphic to a direct product `P × O` of two nontrivial
subgroups of coprime orders. -/
theorem isPGroup_or_exists_mulEquiv_prod [Finite G] [Group.IsNilpotent G] [Nontrivial G] :
    (∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ IsPGroup p G) ∨
      ∃ P O : Subgroup G, Nontrivial P ∧ Nontrivial O ∧ (Nat.card P).Coprime (Nat.card O) ∧
        Nonempty (G ≃* P × O) := by
  obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := G)).ne'
  have : Fact p.Prime := ⟨hp⟩
  -- The primary splitting of `G` at `p` into its `p`-part and its `p'`-part.
  obtain ⟨P, O, hP, hOp, hPO, ⟨e⟩⟩ : ∃ P O : Subgroup G, IsPGroup p P ∧
      (Nat.card O).Coprime p ∧ (Nat.card P).Coprime (Nat.card O) ∧ Nonempty (G ≃* P × O) :=
    ⟨primePart G p, primeComplPart G p, isPGroup_primePart G p, coprime_card_primeComplPart G p,
      coprime_card_primePart_card_primeComplPart G p, ⟨(primePartProdEquiv G p).symm⟩⟩
  have hcard : Nat.card G = Nat.card P * Nat.card O := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod]
  have hO0 : 0 < Nat.card O := Nat.card_pos
  by_cases hO : Nat.card O = 1
  · -- `G` has the order of the `p`-group `P`.
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    exact Or.inl ⟨p, hp, hpG, IsPGroup.of_card (n := k) (by rw [hcard, hO, mul_one, hk])⟩
  · -- The prime divides `|P|`, as it does not divide `|O|`.
    rw [hcard] at hpG
    have hpP : p ∣ Nat.card P := hOp.symm.dvd_of_dvd_mul_right hpG
    refine Or.inr ⟨P, O, ?_, ?_, hPO, ⟨e⟩⟩
    · exact Finite.one_lt_card_iff_nontrivial.mp
        (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hpP))
    · exact Finite.one_lt_card_iff_nontrivial.mp (by omega)

end Erdos1162

module

public import Erdos1162.PrimeDegreeCyclicNormalizer
public import Erdos1162.PrimeDegreeNormalSylow

/-!
# Quotients by transitive normal subgroups in prime degree

For a finite group `G` acting faithfully on `p` points, a transitive normal subgroup `E` has
`|G ⧸ E| ≤ p - 1` (`prime_degree_normal_transitive_quotient_card_le`), and `2|G ⧸ E| ≤ p - 1` when
`E` is perfect (`prime_degree_perfect_normal_transitive_quotient_card_le`). The proof compares the
quotient with the Sylow normalizers by Frattini's argument.
-/

public section

set_option autoImplicit false

open MulAction

namespace Erdos1162

/-- Frattini's argument compares the order of the actual quotient with the
orders of the two Sylow normalizers. -/
private theorem prime_degree_normalizer_product_le {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (E : Subgroup G) [E.Normal] [IsPretransitive E (Fin p)] :
    ∃ P : Sylow p E, Nat.card P = p ∧
      Nat.card (Subgroup.normalizer (P : Set E))*Nat.card (G ⧸ E) ≤ p*(p-1) := by
  let P : Sylow p E := Classical.choice inferInstance
  have hP := prime_degree_sylow_card P
  let H := (P : Subgroup E).map E.subtype
  have hH : Nat.card H = p := by
    dsimp only [H]
    rw [Subgroup.card_map_of_injective E.subtype_injective]
    exact hP
  let N := Subgroup.normalizer (H : Set G)
  let A := Subgroup.normalizer (P : Set E)
  have hAN : A.map E.subtype ≤ N := Subgroup.le_normalizer_map E.subtype
  let π := QuotientGroup.mk' E
  let β := π.comp N.subtype
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective E
  have hE : E.map π = ⊥ := (Subgroup.map_eq_bot_iff E).mpr (QuotientGroup.ker_mk' E).ge
  have hmap : N.map π = ⊤ := by
    have hs := congrArg (fun M : Subgroup G => M.map π) (Sylow.normalizer_sup_eq_top P)
    change (N ⊔ E).map π = (⊤ : Subgroup G).map π at hs
    rwa [Subgroup.map_sup,hE,sup_bot_eq,Subgroup.map_top_of_surjective π hπ] at hs
  have hβ : Function.Surjective β := by
    intro q
    obtain ⟨g,hg,he⟩ := (show q ∈ N.map π from hmap.symm ▸ Subgroup.mem_top q)
    exact ⟨⟨g,hg⟩,he⟩
  let f (a : A) : β.ker :=
    ⟨⟨a.val.val,hAN ⟨a.val,a.property,rfl⟩⟩,(QuotientGroup.eq_one_iff a.val.val).mpr a.val.property⟩
  have hf : Function.Injective f := fun a b he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : β.ker => z.val.val) he))
  have hker := Nat.card_le_card_of_injective f hf
  have htotal := β.ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hβ,Subgroup.card_top] at htotal
  exact ⟨P,hP,(Nat.mul_le_mul_right _ hker).trans
    (htotal.le.trans (card_normalizer_le_of_card_eq_prime Fact.out H hH))⟩

/-- A transitive normal subgroup in prime degree leaves a quotient of order
at most the prime minus one. -/
theorem prime_degree_normal_transitive_quotient_card_le {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (E : Subgroup G) [E.Normal] [IsPretransitive E (Fin p)] : Nat.card (G ⧸ E) ≤ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,h⟩ := prime_degree_normalizer_product_le (p := p) E
  have hle : p ≤ Nat.card (Subgroup.normalizer (P : Set E)) := hP.symm.le.trans
    (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le Subgroup.le_normalizer))
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hle).trans h) hp.pos

/-- A perfect transitive normal subgroup in prime degree leaves a quotient of
order at most half of `p - 1`. -/
theorem prime_degree_perfect_normal_transitive_quotient_card_le {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (E : Subgroup G) [E.Normal] [IsPretransitive E (Fin p)] [Group.IsPerfect E] :
    2*Nat.card (G ⧸ E) ≤ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,h⟩ := prime_degree_normalizer_product_le (p := p) E
  have hle := Nat.mul_le_mul_right (Nat.card (G ⧸ E)) (prime_sylow_two_mul_le_normalizer P hP)
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rw [← mul_assoc,mul_comm p 2]
  exact hle.trans h

/-- info: 'Erdos1162.prime_degree_perfect_normal_transitive_quotient_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_degree_perfect_normal_transitive_quotient_card_le

end Erdos1162

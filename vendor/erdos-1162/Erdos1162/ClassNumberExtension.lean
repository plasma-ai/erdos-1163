module

public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Ring

/-! The class number of a group extension.

For a finite group `G` and a normal subgroup `K`, the number of conjugacy classes of `G` is at
most the product of the numbers of conjugacy classes of `K` and of `G ⧸ K` (Gallagher's
inequality). The proof counts commuting pairs: by Burnside's lemma a finite group `X` has
`k(X) * |X|` commuting pairs. The commuting pairs of `G` over a fixed commuting pair of
`G ⧸ K` lie in a product of two cosets of `K`, and there are at most as many of them as there
are commuting pairs of `K`, because the elements of a coset of `K` commuting with a fixed
element form a coset of a centralizer in `K` or are absent. -/

@[expose] public section

namespace Erdos1162

variable {G : Type*} [Group G]

/-- The commuting pairs `(g, h)` with `g` in a set `A` and `h` in a left coset `y K` are at most
as many as those with `g ∈ A` and `h ∈ K`. -/
private lemma card_commute_coset_le [Finite G] (K : Subgroup G) (A : G → Prop) (y : G) :
    Nat.card {p : G × G // A p.1 ∧ y⁻¹ * p.2 ∈ K ∧ Commute p.1 p.2} ≤
      Nat.card {p : G × G // A p.1 ∧ p.2 ∈ K ∧ Commute p.1 p.2} := by
  -- For each `g`, fix one element `c g` of `y K` commuting with `g`, when there is one.
  obtain ⟨c, hc⟩ : ∃ c : G → G, ∀ g h, y⁻¹ * h ∈ K ∧ Commute g h →
      y⁻¹ * c g ∈ K ∧ Commute g (c g) :=
    ⟨fun g => Classical.epsilon fun h => y⁻¹ * h ∈ K ∧ Commute g h,
      fun g h hh => Classical.epsilon_spec (p := fun h => y⁻¹ * h ∈ K ∧ Commute g h) ⟨h, hh⟩⟩
  -- Translating the second entry by `(c g)⁻¹` moves it from `y K` into `K`.
  refine Nat.card_le_card_of_injective
    (fun p => ⟨(p.1.1, (c p.1.1)⁻¹ * p.1.2), p.2.1, ?_, ?_⟩) ?_
  · have hmem := K.mul_mem (K.inv_mem (hc _ _ p.2.2).1) p.2.2.1
    simpa [mul_assoc] using hmem
  · exact (hc _ _ p.2.2).2.inv_right.mul_right p.2.2.2
  · rintro ⟨⟨g, h⟩, hp⟩ ⟨⟨g', h'⟩, hp'⟩ he
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain rfl := mul_left_cancel he
    rfl

/-- Swapping the two entries matches the commuting pairs `(g, h)` with `g ∈ A` and `h ∈ B` with
those with `g ∈ B` and `h ∈ A`. -/
private lemma card_commute_swap (A B : G → Prop) :
    Nat.card {p : G × G // A p.1 ∧ B p.2 ∧ Commute p.1 p.2} =
      Nat.card {p : G × G // B p.1 ∧ A p.2 ∧ Commute p.1 p.2} :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodComm G G) fun _ =>
    ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃.symm⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃.symm⟩⟩)

/-- The commuting pairs in a product of two left cosets `x K` and `y K` are at most as many as
the commuting pairs of `K`. -/
private lemma card_commute_coset_coset_le [Finite G] (K : Subgroup G) (x y : G) :
    Nat.card {p : G × G // x⁻¹ * p.1 ∈ K ∧ y⁻¹ * p.2 ∈ K ∧ Commute p.1 p.2} ≤
      Nat.card {p : K × K // Commute p.1 p.2} := by
  have hK : Nat.card {p : K × K // Commute p.1 p.2} =
      Nat.card {p : G × G // p.1 ∈ K ∧ p.2 ∈ K ∧ Commute p.1 p.2} :=
    Nat.card_congr
      { toFun := fun p => ⟨(p.1.1, p.1.2), p.1.1.2, p.1.2.2, p.2.map K.subtype⟩
        invFun := fun p => ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩), Subtype.ext p.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  calc Nat.card {p : G × G // x⁻¹ * p.1 ∈ K ∧ y⁻¹ * p.2 ∈ K ∧ Commute p.1 p.2}
      ≤ Nat.card {p : G × G // x⁻¹ * p.1 ∈ K ∧ p.2 ∈ K ∧ Commute p.1 p.2} :=
        card_commute_coset_le K (fun g => x⁻¹ * g ∈ K) y
    _ = Nat.card {p : G × G // p.1 ∈ K ∧ x⁻¹ * p.2 ∈ K ∧ Commute p.1 p.2} :=
        card_commute_swap (fun g => x⁻¹ * g ∈ K) (· ∈ K)
    _ ≤ Nat.card {p : G × G // p.1 ∈ K ∧ p.2 ∈ K ∧ Commute p.1 p.2} :=
        card_commute_coset_le K (· ∈ K) x
    _ = Nat.card {p : K × K // Commute p.1 p.2} := hK.symm

/-- The commuting pairs of `G` are at most as many as the commuting pairs of `K` times those of
`G ⧸ K`. -/
private lemma card_commute_le_mul_quotient [Finite G] (K : Subgroup G) [K.Normal] :
    Nat.card {p : G × G // Commute p.1 p.2} ≤
      Nat.card {p : K × K // Commute p.1 p.2} *
        Nat.card {q : (G ⧸ K) × (G ⧸ K) // Commute q.1 q.2} := by
  let f : {p : G × G // Commute p.1 p.2} → {q : (G ⧸ K) × (G ⧸ K) // Commute q.1 q.2} :=
    fun p => ⟨((p.1.1 : G ⧸ K), (p.1.2 : G ⧸ K)), p.2.map (QuotientGroup.mk' K)⟩
  -- Every fibre of `f` lies in a product of two cosets of `K`.
  have hfib : ∀ q, Nat.card {p // f p = q} ≤ Nat.card {p : K × K // Commute p.1 p.2} := by
    rintro ⟨⟨a, b⟩, hq⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    refine le_trans ?_ (card_commute_coset_coset_le K x y)
    refine Nat.card_le_card_of_injective (fun p => ⟨p.1.1, ?_, ?_, p.1.2⟩) ?_
    · exact QuotientGroup.eq.mp (congrArg (fun q => q.1.1) p.2).symm
    · exact QuotientGroup.eq.mp (congrArg (fun q => q.1.2) p.2).symm
    · intro p p' h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
  have : Fintype {q : (G ⧸ K) × (G ⧸ K) // Commute q.1 q.2} := Fintype.ofFinite _
  calc Nat.card {p : G × G // Commute p.1 p.2}
      = Nat.card (Σ q, {p // f p = q}) := Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ q, Nat.card {p // f p = q} := Nat.card_sigma
    _ ≤ ∑ _q, Nat.card {p : K × K // Commute p.1 p.2} := Finset.sum_le_sum fun q _ => hfib q
    _ = Nat.card {p : K × K // Commute p.1 p.2} *
          Nat.card {q : (G ⧸ K) × (G ⧸ K) // Commute q.1 q.2} := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
          mul_comm]

/-- **Gallagher's inequality.** For a finite group `G` and a normal subgroup `K`, the number of
conjugacy classes of `G` is at most the number of conjugacy classes of `K` times the number of
conjugacy classes of `G ⧸ K`. -/
theorem card_conjClasses_le_mul_card_conjClasses_quotient [Finite G] (K : Subgroup G)
    [K.Normal] :
    Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses K) * Nat.card (ConjClasses (G ⧸ K)) := by
  have hpairs := card_commute_le_mul_quotient K
  rw [card_comm_eq_card_conjClasses_mul_card, card_comm_eq_card_conjClasses_mul_card,
    card_comm_eq_card_conjClasses_mul_card] at hpairs
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := G))
  calc Nat.card (ConjClasses G) * Nat.card G
      ≤ Nat.card (ConjClasses K) * Nat.card K *
          (Nat.card (ConjClasses (G ⧸ K)) * Nat.card (G ⧸ K)) := hpairs
    _ = Nat.card (ConjClasses K) * Nat.card (ConjClasses (G ⧸ K)) * Nat.card G := by
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K]
        ring

end Erdos1162

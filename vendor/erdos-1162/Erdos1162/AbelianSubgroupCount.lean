module

public import Erdos1162.OddSubgroupCount
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Subgroup counts of finite abelian groups

For a subgroup `P` of a finite abelian group `G` with order coprime to its index,
`card_subgroups_le_of_coprime_index` gives `#Sub(G) ≤ #Sub(P) · #Sub(G/P)`. If `|G| = 2^a u` with
`u` odd and `u ≤ 3^b`, `card_subgroups_abelian_le` gives
`#Sub(G) ≤ (a+1) 2^⌊(a+1)²/4⌋ · (b+1) 3^⌊(b+1)²/4⌋`.
-/

public section

open scoped IsMulCommutative

namespace Erdos1162

/-- In a finite abelian group, a subgroup is determined by its intersection
with a subgroup of coprime order and index, and its image in the quotient. -/
theorem card_subgroups_le_of_coprime_index {G : Type*} [CommGroup G] [Finite G]
    (P : Subgroup G) (hcop : (Nat.card P).Coprime P.index) :
    Nat.card (Subgroup G) ≤ Nat.card (Subgroup P) * Nat.card (Subgroup (G ⧸ P)) := by
  let q := QuotientGroup.mk' P
  let encode (H : Subgroup G) := (H.subgroupOf P, H.map q)
  have recover {H K : Subgroup G} (h₁ : H.subgroupOf P ≤ K.subgroupOf P)
      (h₂ : H.map q ≤ K.map q) : H ≤ K := by
    intro x hx
    have hindex : x ^ P.index ∈ K := @h₁ ⟨x ^ P.index, P.pow_index_mem x⟩ (H.pow_mem hx _)
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (h₂ (Subgroup.mem_map_of_mem q hx))
    have hxy : x / y ∈ P := (QuotientGroup.eq_one_iff _).mp (by
      change q (x / y) = 1
      rw [map_div, hyx, div_self'])
    have hp : (x / y) ^ Nat.card P = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨x/y, hxy⟩ : P)))
    have he : x ^ Nat.card P = y ^ Nat.card P := div_eq_one.mp (by simpa only [div_pow] using hp)
    apply (QuotientGroup.eq_one_iff x).mp
    apply (pow_eq_one_iff_of_coprime hcop).mp
    exact ⟨by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, he]; exact K.pow_mem hy _,
           by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hindex⟩
  have hi : Function.Injective encode := fun H K he =>
    le_antisymm (recover (congrArg Prod.fst he).le (congrArg Prod.snd he).le)
      (recover (congrArg Prod.fst he).ge (congrArg Prod.snd he).ge)
  exact (Nat.card_le_card_of_injective encode hi).trans_eq (Nat.card_prod _ _)

/-- Select a subgroup of order `2^a` and the quotient of odd order `u`. -/
theorem binary_and_odd_subgroup_counts {G : Type*} [CommGroup G] [Finite G] (a u : ℕ)
    (hcard : Nat.card G = 2^a * u) (hu : Odd u) :
    ∃ P : Subgroup G, Nat.card P = 2^a ∧ Nat.card (G ⧸ P) = u ∧
      Nat.card (Subgroup G) ≤ Nat.card (Subgroup P) * Nat.card (Subgroup (G ⧸ P)) := by
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (show 2^a ∣ Nat.card G from ⟨u, hcard⟩)
  have hs := P.card_mul_index
  rw [hP, hcard] at hs
  have hidx : P.index = u := Nat.eq_of_mul_eq_mul_left (by positivity) hs
  refine ⟨P, hP, hidx, card_subgroups_le_of_coprime_index P ?_⟩
  rw [hP, hidx]
  exact hu.coprime_two_left.pow_left a

/-- Split the subgroup count of a finite abelian group into binary and
odd-order contributions, using separate bounds for each. -/
theorem card_subgroups_abelian_le {G : Type*} [Group G] [IsMulCommutative G] [Finite G]
    (a b u : ℕ) (hcard : Nat.card G = 2^a * u) (hu : Odd u) (hb : u ≤ 3^b) :
    Nat.card (Subgroup G) ≤ ((a + 1) * 2 ^ ((a + 1)^2 / 4)) *
      ((b + 1) * 3 ^ ((b + 1)^2 / 4)) := by
  obtain ⟨P,hP,hQ,h⟩ := binary_and_odd_subgroup_counts a u hcard hu
  exact h.trans (Nat.mul_le_mul (card_subgroups_pGroup_le 2 a hP)
    (card_subgroups_odd_le b (hQ.symm ▸ hu) (hQ.symm ▸ hb)))

end Erdos1162

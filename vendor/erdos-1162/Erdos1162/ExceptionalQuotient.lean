module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Noncommutative quotients when the commutator subgroup is the center

When the commutator subgroup of `G` equals its center and has prime order, every normal subgroup
with a noncommutative quotient is trivial (`normal_eq_bot_of_commutator_eq_center`). For a group
isomorphic to one whose commutator subgroup is its center of order two,
`quotient_eq_bot_and_card_center_eq_two` shows that a noncommutative quotient `G ⧸ K` has `K = ⊥`
and has center and commutator subgroup of order two.
-/

public section

namespace Erdos1162

/-- A subgroup of a subgroup of prime order is trivial or the whole of it. -/
private theorem eq_bot_or_eq_of_le_of_prime_card {G : Type*} [Group G] {P K : Subgroup G}
    (hP : (Nat.card P).Prime) (hKP : K ≤ P) : K = ⊥ ∨ K = P := by
  have : Finite P := Nat.finite_of_card_ne_zero hP.ne_zero
  rcases (Nat.dvd_prime hP).mp (Subgroup.card_dvd_of_le hKP) with h | h
  · exact Or.inl (Subgroup.card_eq_one.mp h)
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge hKP h.ge)

/-- When the commutator subgroup is the center and has prime order, a normal subgroup with a
noncommutative quotient is trivial. -/
theorem normal_eq_bot_of_commutator_eq_center {G : Type*} [Group G]
    (hZ : commutator G = Subgroup.center G) (hp : (Nat.card (commutator G)).Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ IsMulCommutative (G ⧸ K)) : K = ⊥ := by
  have hmeet : K ⊓ commutator G = ⊥ := by
    rcases eq_bot_or_eq_of_le_of_prime_card hp (inf_le_right : K ⊓ commutator G ≤ _) with h | h
    · exact h
    · exact absurd (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
        (h ▸ inf_le_left)) hK
  have hcomm : ⁅K, (⊤ : Subgroup G)⁆ ≤ K ⊓ commutator G :=
    le_inf (Subgroup.commutator_le_left K ⊤) (Subgroup.commutator_mono le_top le_rfl)
  rw [hmeet, le_bot_iff, Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.coe_top,
    Subgroup.centralizer_univ, ← hZ] at hcomm
  rwa [inf_eq_left.mpr hcomm] at hmeet

/-- A noncommutative quotient of a copy of a group whose commutator subgroup is its center of
order two is the group itself, with center and commutator subgroup of order two. -/
theorem quotient_eq_bot_and_card_center_eq_two {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hZ : commutator H = Subgroup.center H)
    (h2 : Nat.card (commutator H) = 2) (K : Subgroup G) [K.Normal]
    (hK : ¬ IsMulCommutative (G ⧸ K)) :
    K = ⊥ ∧ Nat.card (Subgroup.center (G ⧸ K)) = 2 ∧
      Nat.card (commutator (G ⧸ K)) = 2 := by
  have hcommG : (commutator G).map (e : G →* H) = commutator H :=
    map_commutator_of_surjective e.surjective
  have hZG : commutator G = Subgroup.center G :=
    Subgroup.map_injective e.injective (hcommG.trans (hZ.trans (Subgroup.map_center_eq e).symm))
  have hcardG : Nat.card (commutator G) = 2 := by
    rw [← h2, ← hcommG, Subgroup.card_map_of_injective e.injective]
  have hbot := normal_eq_bot_of_commutator_eq_center hZG (hcardG ▸ Nat.prime_two) K hK
  subst hbot
  let q : G ⧸ (⊥ : Subgroup G) ≃* G := QuotientGroup.quotientBot
  refine ⟨rfl, ?_, ?_⟩
  · rw [Nat.card_congr (Subgroup.centerCongr q).toEquiv, ← hZG, hcardG]
  · have hmap : (commutator (G ⧸ (⊥ : Subgroup G))).map (q : G ⧸ (⊥ : Subgroup G) →* G) =
        commutator G := map_commutator_of_surjective q.surjective
    rw [← Subgroup.card_map_of_injective (f := (q : G ⧸ (⊥ : Subgroup G) →* G)) q.injective,
      hmap, hcardG]

end Erdos1162

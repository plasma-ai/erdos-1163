module

public import Erdos1162.QuotientFixingCover
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.GroupTheory.Sylow

/-!
# Sylow covers fixing a pair of points

If `U ⧸ M` is a `p`-group and `p` does not divide `C(w, k)`, then some `k`-subset `s` satisfies: for
every `g ∈ U` there is `m ∈ M` with `m s = g s` (`exists_setwise_match_of_pGroup_quotient`). For a
proper primitive `U ≤ S_w` with `U ⧸ M` a `p`-group and `p ∤ C(w, 2)`,
`quotient_has_sylow_pair_comparator` gives a subgroup of `S_{w-2}` mapping onto `U ⧸ M`.
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- If the quotient is a p-group and p does not divide the number of
k-subsets, an ambient Sylow subgroup fixes a k-subset and still maps
onto the quotient. -/
theorem exists_setwise_match_of_pGroup_quotient {w p k : ℕ} (hp : p.Prime)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hQ : IsPGroup p (U ⧸ M)) (hk : ¬ p ∣ w.choose k) :
    ∃ s : Set (Fin w), s.ncard = k ∧
      ∀ g : U, ∃ m : M, (m.val : U) • s = g • s := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p U := Sylow.nonempty.some
  let q := QuotientGroup.mk' M
  let S := P.mapSurjective (QuotientGroup.mk'_surjective M)
  have htop : (S : Subgroup (U ⧸ M)) = ⊤ :=
    (S.is_maximal' (hQ.of_injective (⊤ : Subgroup (U ⧸ M)).subtype
      (Subgroup.subtype_injective _)) le_top).symm
  have hmap : (P : Subgroup U).map q = ⊤ := htop
  have hc : ¬ p ∣ Nat.card (Set.powersetCard (Fin w) k) := by
    simpa only [Set.powersetCard.card, Nat.card_fin] using hk
  obtain ⟨s, hs⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card _ hc
  refine ⟨s, Set.powersetCard.ncard_eq s, ?_⟩
  intro g
  have hqg : q g ∈ (P : Subgroup U).map q := hmap.symm ▸ Subgroup.mem_top _
  obtain ⟨z, hz, he⟩ := hqg
  let a : (P : Subgroup U) := ⟨z, hz⟩
  have ha : (a.val : U) • (s : Set (Fin w)) = s := by
    change a ∈ stabilizer (P : Subgroup U) (s : Set (Fin w))
    rw [← Set.powersetCard.stabilizer_coe]
    exact (mem_fixedPoints.1 hs) a
  have hmem : g * z⁻¹ ∈ M := by
    apply (QuotientGroup.eq_one_iff _).1
    change q (g * z⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  refine ⟨⟨g * z⁻¹, hmem⟩, ?_⟩
  change (g * z⁻¹) • (s : Set (Fin w)) = g • (s : Set (Fin w))
  rw [mul_smul]
  congr 1
  calc
    z⁻¹ • (s : Set (Fin w)) = z⁻¹ • (z • (s : Set (Fin w))) :=
      congrArg (z⁻¹ • ·) ha.symm
    _ = s := inv_smul_smul z _

/-- A proper primitive action has a two-label saving when its quotient is
a p-group and p does not divide its number of unordered pairs. -/
theorem quotient_has_sylow_pair_comparator {w p : ℕ} (hp : p.Prime)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hP : IsPreprimitive U (Fin w)) (hU : U ≠ ⊤)
    (hQ : IsPGroup p (U ⧸ M)) (hk : ¬ p ∣ w.choose 2) :
    ∃ (C : Subgroup (Perm (Fin (w - 2)))) (f : C →* U ⧸ M),
      Function.Surjective f := by
  obtain ⟨s, hs, hm⟩ := exists_setwise_match_of_pGroup_quotient hp U M hQ hk
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.1 hs
  exact quotient_has_unordered_pair_comparator U M hP hU hxy hm

end Erdos1162

/-- info: 'Erdos1162.quotient_has_sylow_pair_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.quotient_has_sylow_pair_comparator

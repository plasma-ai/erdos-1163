module

public import Erdos1162.TransitiveGeneration

/-!
# Rank under extensions and of groups of prime-power order

`rank_le_rank_ker_add_rank_range` bounds the rank of a finite group by the rank of the kernel plus
the rank of the range of any homomorphism, since kernel generators and lifts of range generators
generate the source, and `rank_le_exponent_of_prime_power_card` shows that a group of order `p^k`
needs at most `k` generators.
-/

@[expose] public section

namespace Erdos1162

/-- Generators of the kernel together with lifts of generators of the
range generate the source. -/
theorem rank_le_rank_ker_add_rank_range {G Q : Type*} [Group G] [Group Q]
    [Finite G] (f : G →* Q) : Group.rank G ≤ Group.rank f.ker + Group.rank f.range := by
  classical
  obtain ⟨s, hs, hsgen⟩ := Group.rank_spec f.ker
  obtain ⟨t, ht, htgen⟩ := Group.rank_spec f.range
  choose lift hlift using f.rangeRestrict_surjective
  let S : Finset G := s.map ⟨f.ker.subtype, f.ker.subtype_injective⟩
  let T : Finset G := t.image lift
  let H : Subgroup G := Subgroup.closure (↑(S ∪ T) : Set G)
  have hS : Subgroup.closure (S : Set G) = f.ker := by
    rw [show S = s.map ⟨f.ker.subtype, f.ker.subtype_injective⟩ from rfl, Finset.coe_map]
    change Subgroup.closure (f.ker.subtype '' (s : Set f.ker)) = f.ker
    rw [← MonoidHom.map_closure, hsgen, ← MonoidHom.range_eq_map, f.ker.range_subtype]
  have hT : T.image f.rangeRestrict = t := by
    simp only [T, Finset.image_image, Function.comp_def, hlift, Finset.image_id']
  have hker : f.ker ≤ H := by
    rw [← hS]
    exact Subgroup.closure_mono (fun _ hx => Finset.mem_union.mpr (Or.inl hx))
  have himage : H.map f.rangeRestrict = ⊤ := by
    have hmap : (Subgroup.closure (T : Set G)).map f.rangeRestrict = ⊤ := by
      rw [MonoidHom.map_closure, ← Finset.coe_image, hT]
      exact htgen
    apply top_unique
    rw [← hmap]
    exact Subgroup.map_mono (Subgroup.closure_mono (fun _ hx => Finset.mem_union.mpr (Or.inr hx)))
  have hker' : f.rangeRestrict.ker ≤ H := by rwa [MonoidHom.ker_rangeRestrict]
  have hH : H = ⊤ := by
    rw [← Subgroup.comap_map_eq_self hker', himage, Subgroup.comap_top]
  have hScard : S.card = Group.rank f.ker := (Finset.card_map _).trans hs
  have hTcard : T.card ≤ Group.rank f.range := Finset.card_image_le.trans_eq ht
  calc
    Group.rank G ≤ (S ∪ T).card := Group.rank_le hH
    _ ≤ S.card + T.card := Finset.card_union_le S T
    _ ≤ Group.rank f.ker + Group.rank f.range := Nat.add_le_add hScard.le hTcard

/-- A finite group of order `p^k`, for prime `p`, needs at most `k`
generators. -/
theorem rank_le_exponent_of_prime_power_card {G : Type*} [Group G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hcard : Nat.card G = p^k) : Group.rank G ≤ k := by
  have hbot : Group.rank (⊥ : Subgroup G) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hgen : Subgroup.closure (↑(∅ : Finset (⊥ : Subgroup G)) : Set (⊥ : Subgroup G)) = ⊤ := by
      rw [Finset.coe_empty, Subgroup.closure_empty]
      exact (Subgroup.subsingleton_iff.mpr inferInstance).elim _ _
    simpa only [Finset.card_empty] using
      (Group.rank_le (S := (∅ : Finset (⊥ : Subgroup G))) hgen)
  simpa only [hbot, Subgroup.index_bot, hcard, hp.primeFactorsList_pow,
    List.length_replicate, zero_add] using rank_le_rank_add_index_factors (⊥ : Subgroup G)

end Erdos1162

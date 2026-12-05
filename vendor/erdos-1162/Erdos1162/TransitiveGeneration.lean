module

public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Erdos1162.TransitiveDegreeBound
public import Erdos1162.TransitiveGeneratorBudget
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Generator bounds for transitive permutation groups

For a subgroup `H` of a finite group `G`, `rank_le_rank_add_index_factors` bounds `rk(G)` by `rk(H)`
plus the number of prime factors of `[G : H]` with multiplicity, and `rk(G) ≤ log₂ |G|`. The
hypothesis `TransitiveGroupGeneratorBound` asks for at most `⌈w / √(log₂ w)⌉` generators for every
transitive permutation group of degree `w ≥ 2`. The bound holds for abelian groups, groups with
cyclic point stabilizers and groups of fixed polynomial order in sufficiently large degree, reducing
the general question to large order and large stabilizer rank.
-/

@[expose] public section

open Filter MulAction

namespace Erdos1162

private theorem extend_generators {G : Type*} [Group G] [Finite G] (s : Finset G) :
    ∃ t : Finset G, Subgroup.closure (t : Set G) = ⊤ ∧
      t.card ≤ s.card + (Subgroup.closure (s : Set G)).index.primeFactorsList.length := by
  classical
  let H := Subgroup.closure (s : Set G)
  by_cases h : H = ⊤
  · exact ⟨s, h, Nat.le_add_right _ _⟩
  have hn : ¬ ∀ x : G, x ∈ H := fun ha => h (eq_top_iff.mpr (fun x _ => ha x))
  obtain ⟨x, hx⟩ := not_forall.mp hn
  let s' := insert x s
  let K := Subgroup.closure (s' : Set G)
  have hHK : H < K := by
    have hHK : H ≤ K := Subgroup.closure_mono (fun _ hy => Finset.mem_insert_of_mem hy)
    exact lt_of_le_of_ne hHK (fun h => hx (h ▸ Subgroup.subset_closure (Finset.mem_insert_self x s)))
  have hi : H.relIndex K * K.index = H.index := Subgroup.relIndex_mul_index hHK.le
  have hr₀ : H.relIndex K ≠ 0 := by
    intro he
    exact H.index_ne_zero_of_finite (by simpa [he] using hi.symm)
  have hr₁ : H.relIndex K ≠ 1 := fun h => hHK.not_ge (Subgroup.relIndex_eq_one.mp h)
  have hlen := (Nat.perm_primeFactorsList_mul hr₀ K.index_ne_zero_of_finite).length_eq
  rw [hi, List.length_append] at hlen
  have hr : 0 < (H.relIndex K).primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by omega))
  have hdec : K.index.primeFactorsList.length < H.index.primeFactorsList.length := by omega
  obtain ⟨t, ht, hcard⟩ := extend_generators s'
  refine ⟨t, ht, ?_⟩
  have hcard' : s'.card ≤ s.card + 1 := Finset.card_insert_le _ _
  change t.card ≤ s'.card + K.index.primeFactorsList.length at hcard
  change t.card ≤ s.card + H.index.primeFactorsList.length
  omega
termination_by (Subgroup.closure (s : Set G)).index.primeFactorsList.length
decreasing_by simpa only [K, H, s', Finset.coe_insert] using hdec

private theorem subgroup_generators {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ s : Finset G, Subgroup.closure (s : Set G) = H ∧ s.card = Group.rank H := by
  classical
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec H
  refine ⟨s.map ⟨H.subtype, H.subtype_injective⟩, ?_, (Finset.card_map _).trans hs⟩
  rw [Finset.coe_map]
  change Subgroup.closure (H.subtype '' (s : Set H)) = H
  rw [← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map, H.range_subtype]

/-- A subgroup of index m needs at most one new generator per prime factor
of m, counted with multiplicity, to generate its ambient finite group. -/
theorem rank_le_rank_add_index_factors {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Group.rank G ≤ Group.rank H + H.index.primeFactorsList.length := by
  obtain ⟨t, ht, hcard⟩ := subgroup_generators H
  obtain ⟨u, hu, huCard⟩ := extend_generators t
  exact (Group.rank_le hu).trans (by simpa only [ht, hcard] using huCard)

/-- For a transitive action, the index of a point stabilizer is its degree. -/
theorem transitive_rank_le_stabilizer {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [IsPretransitive G X] (x : X) :
    Group.rank G ≤ Group.rank (stabilizer G x) + (Nat.card X).primeFactorsList.length := by
  simpa only [index_stabilizer_of_transitive] using rank_le_rank_add_index_factors (stabilizer G x)

/-- One element outside a maximal subgroup completes a generating set. -/
theorem rank_le_stabilizer_add_one_of_primitive {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [Nontrivial X] [IsPreprimitive G X] (x : X) :
    Group.rank G ≤ Group.rank (stabilizer G x) + 1 := by
  classical
  let H := stabilizer G x
  have hmax : IsCoatom H := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x
  have hn : ¬ ∀ g : G, g ∈ H := fun ha => hmax.1 (eq_top_iff.mpr (fun g _ => ha g))
  obtain ⟨g, hg⟩ := not_forall.mp hn
  obtain ⟨s, hs, hsCard⟩ := subgroup_generators H
  have hlt : H < Subgroup.closure (↑(insert g s : Finset G) : Set G) := by
    rw [← hs]
    apply lt_of_le_of_ne (Subgroup.closure_mono (fun _ hk => Finset.mem_insert_of_mem hk))
    exact fun he => hg (hs ▸ he ▸ Subgroup.subset_closure (Finset.mem_insert_self g s))
  exact (Group.rank_le (hmax.2 _ hlt)).trans ((Finset.card_insert_le _ _).trans_eq (congrArg (· + 1) hsCard))

private theorem exists_generators_of_rank_le {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : Group.rank G ≤ n) : ∃ s : Finset G, Subgroup.closure (s : Set G) = ⊤ ∧ s.card ≤ n := by
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec G
  exact ⟨s, hgen, hs.le.trans hn⟩

/-- The binary logarithm of its order bounds the rank of a finite group. -/
theorem rank_le_natLog_card (G : Type*) [Group G] [Finite G] :
    Group.rank G ≤ Nat.log 2 (Nat.card G) := by
  have hrank : Group.rank G ≤ (Nat.card G).primeFactorsList.length := by
    obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset G)
    exact (Group.rank_le hs).trans (by simpa using hcard)
  exact hrank.trans (primeFactors_length_le_log (Nat.card_pos (α := G)).ne')

/-- Each new generator at least doubles the order of the generated subgroup. -/
theorem rank_le_logb_card (G : Type*) [Group G] [Finite G] :
    (Group.rank G : ℝ) ≤ Real.logb 2 (Nat.card G) := by
  have hlog := rank_le_natLog_card G
  exact (show (Group.rank G : ℝ) ≤ Nat.log 2 (Nat.card G) by exact_mod_cast hlog).trans
    (Real.natLog_le_logb _ _)

/-- For each fixed polynomial order bound, all permutation groups within that bound
satisfy Tracey's generator estimate in sufficiently large degree. -/
theorem eventually_generators_of_polynomial_order (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Subgroup (Equiv.Perm (Fin n)), Nat.card G ≤ n ^ k →
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
        S.card ≤ transitiveGeneratorCeiling n := by
  filter_upwards [eventually_logb_mul_le_tracey k] with n hn
  intro G hG
  apply exists_generators_of_rank_le
  have hcard : (Nat.card G : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hG
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast (Nat.card_pos (α := G))) hcard
  rw [Real.logb_pow] at hlog
  exact Nat.cast_le.mp (((rank_le_logb_card G).trans hlog).trans
    (hn.trans (Nat.le_ceil _)))

/-- Every transitive group with a cyclic point stabilizer satisfies the required ceiling. -/
theorem transitive_generation_of_cyclic_stabilizer {w : ℕ} (hw : 2 ≤ w)
    (G : Subgroup (Equiv.Perm (Fin w))) [IsPretransitive G (Fin w)] (x : Fin w)
    [IsCyclic (stabilizer G x)] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ transitiveGeneratorCeiling w := by
  classical
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (stabilizer G x))
  have h₁ : Group.rank (stabilizer G x) ≤ 1 := by
    apply le_trans (Group.rank_le (S := {g}) ?_) (Finset.card_singleton g).le
    simpa only [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] using hg
  apply exists_generators_of_rank_le
  have hr := transitive_rank_le_stabilizer (G := G) x
  rw [Nat.card_fin] at hr
  have h₂ : w.primeFactorsList.length < transitiveGeneratorCeiling w :=
    primeFactors_length_lt_tracey_ceiling hw
  omega

/-- A faithful transitive abelian action has a trivial point stabilizer. -/
private theorem abelian_stabilizer_eq_bot {G X : Type*} [Group G] [IsMulCommutative G]
    [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] (x : X) :
    stabilizer G x = ⊥ := by
  apply bot_unique
  intro g hg
  change g = 1
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨k, rfl⟩ := exists_smul_eq G x y
  rw [one_smul, ← mul_smul, mul_comm' g k, mul_smul, mem_stabilizer_iff.mp hg]

/-- All abelian transitive permutation groups satisfy the coarse Tracey bound. -/
theorem transitive_generation_of_abelian {w : ℕ} (hw : 2 ≤ w) (G : Subgroup (Equiv.Perm (Fin w)))
    [IsPretransitive G (Fin w)] [IsMulCommutative G] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ transitiveGeneratorCeiling w := by
  let x : Fin w := ⟨0, by omega⟩
  let : IsCyclic (stabilizer G x) := by rw [abelian_stabilizer_eq_bot]; infer_instance
  exact transitive_generation_of_cyclic_stabilizer hw G x

/-- The generator bound for transitive groups: every transitive permutation group of
degree `w ≥ 2` is generated by at most `⌈w / √(log₂ w)⌉` elements. This is a
hypothesis of the project, a coarse form of Tracey's bound; it is not proved here. -/
def TransitiveGroupGeneratorBound : Prop :=
  ∀ (w : ℕ) (G : Subgroup (Equiv.Perm (Fin w))), 2 ≤ w → IsPretransitive G (Fin w) →
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ transitiveGeneratorCeiling w

/-- Any counterexample must have large order and large point stabilizer rank.
For a primitive action, the stabilizer needs at most one additional generator. -/
theorem transitiveGeneratorBound_iff_high_stabilizer_rank :
    TransitiveGroupGeneratorBound ↔
      ∀ (w : ℕ) (G : Subgroup (Equiv.Perm (Fin w))), 2 ≤ w → IsPretransitive G (Fin w) →
        2 ^ (transitiveGeneratorCeiling w + 1) ≤ Nat.card G →
        (∀ x : Fin w, transitiveGeneratorCeiling w <
          Group.rank (stabilizer G x) + w.primeFactorsList.length) →
        (IsPreprimitive G (Fin w) → ∀ x : Fin w,
          transitiveGeneratorCeiling w < Group.rank (stabilizer G x) + 1) →
        ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ S.card ≤ transitiveGeneratorCeiling w := by
  refine ⟨fun h w G hw ht _ _ _ => h w G hw ht, ?_⟩
  intro h w G hw ht
  let := ht
  by_cases hRank : Group.rank G ≤ transitiveGeneratorCeiling w
  · exact exists_generators_of_rank_le hRank
  · apply h w G hw ht
    · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.card_pos (α := G)).ne').mp
      exact Nat.succ_le_of_lt ((lt_of_not_ge hRank).trans_le (rank_le_natLog_card G))
    · intro x
      simpa only [Nat.card_fin] using (lt_of_not_ge hRank).trans_le (transitive_rank_le_stabilizer (G := G) x)
    · intro hp x
      let := hp
      let : Nontrivial (Fin w) := Finite.one_lt_card_iff_nontrivial.mp
        (by simpa only [Nat.card_fin] using (show 1 < w by omega))
      exact (lt_of_not_ge hRank).trans_le (rank_le_stabilizer_add_one_of_primitive (G := G) x)

end Erdos1162

module

public import Erdos1163.RestrictedLargePrimeSupport
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Orbit merging by prime-order permutations

The cycle comparisons in Manning's support argument use powers of the same
prime-order permutation and keep track of the points those cycles add.
-/

@[expose] public section

namespace Erdos1163

open Equiv Equiv.Perm MulAction
open scoped Pointwise

/-- A nonidentity power of a prime-order permutation has the same cycles. -/
theorem sameCycle_pow_iff_of_prime_order {X : Type*} {g : Perm X} {p k : ℕ}
    (hp : p.Prime) (hg : orderOf g = p) (hk : 0 < k) (hkp : k < p) {x y : X} :
    (g ^ k).SameCycle x y ↔ g.SameCycle x y := by
  refine ⟨SameCycle.of_pow, ?_⟩
  rintro ⟨m, hm⟩
  have hcop : Nat.Coprime k (orderOf g) := by
    rw [hg, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hk hkp
  have hmem : g ∈ Subgroup.zpowers (g ^ k) := mem_zpowers_pow_iff.mpr hcop
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ((Subgroup.zpowers (g ^ k)).zpow_mem hmem m)
  exact ⟨n, hn ▸ hm⟩

/-- The number of nontrivial cycles of a prime-order permutation is its
motion divided by its order. -/
theorem prime_mul_card_cycleFactorsFinset_eq_support {X : Type*}
    [Fintype X] [DecidableEq X] {g : Perm X} {p : ℕ}
    (hp : p.Prime) (hg : orderOf g = p) :
    p * g.cycleFactorsFinset.card = g.support.card := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpow : g ^ p = 1 := hg ▸ pow_orderOf_eq_one g
  have hc : g.cycleType.card = g.cycleFactorsFinset.card := by
    simp [cycleType_def]
  rw [← hc, ← g.sum_cycleType]
  conv_rhs => rw [cycleType_of_pow_prime_eq_one hpow]
  simp [Nat.mul_comm]

/-- More than `q` moved points of an order-`p` permutation moving at most
`p * q` points have two distinct representatives in one cycle. -/
theorem exists_distinct_sameCycle_of_card_gt {X : Type*} [Fintype X] [DecidableEq X]
    {g : Perm X} {p q : ℕ} (hp : p.Prime) (hg : orderOf g = p)
    (hmotion : g.support.card ≤ p * q) {S : Finset X} (hS : S ⊆ g.support)
    (hcard : q < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ g.SameCycle x y := by
  classical
  by_contra! h
  let f (x : S) : g.cycleFactorsFinset :=
    ⟨g.cycleOf x.val, cycleOf_mem_cycleFactorsFinset_iff.mpr (hS x.property)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    exact h x.val x.property y.val y.property hne ((sameCycle_iff_cycleOf_eq_of_mem_support
      (hS x.property) (hS y.property)).mpr (congrArg Subtype.val hxy))
  have hn := Nat.card_le_card_of_injective f hf
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hn
  have hq : g.cycleFactorsFinset.card ≤ q := Nat.le_of_mul_le_mul_left (by
    rw [prime_mul_card_cycleFactorsFinset_eq_support hp hg]
    exact hmotion) hp.pos
  exact (not_le_of_gt hcard) (hn.trans hq)

/-- The points outside a set whose cycles meet the set. -/
noncomputable def outsideCyclePoints {X : Type*} [Fintype X] [DecidableEq X]
    (g : Perm X) (S : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter fun x => x ∉ S ∧ ∃ y ∈ S, g.SameCycle x y

theorem mem_outsideCyclePoints_iff {X : Type*} [Fintype X] [DecidableEq X]
    {g : Perm X} {S : Finset X} {x : X} :
    x ∈ outsideCyclePoints g S ↔ x ∉ S ∧ ∃ y ∈ S, g.SameCycle x y := by
  classical
  simp [outsideCyclePoints]

private theorem card_map_pow_sdiff_lt_of_outside_to_outside {X : Type*}
    [Fintype X] [DecidableEq X] {g : Perm X} {S : Finset X} {u : ℕ}
    {x : X} (hx : x ∉ S) (hy : (g ^ u) x ∈ outsideCyclePoints g S) :
    ((S.map (g ^ u).toEmbedding) \ S).card < (outsideCyclePoints g S).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hzMap, hzS⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hzMap
    exact mem_outsideCyclePoints_iff.mpr ⟨hzS, y, hy, SameCycle.rfl.pow_left⟩
  · intro he
    obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp (he.symm ▸ hy)).1
    exact hx ((g ^ u).injective heq ▸ hy)

/-- The minimality comparison in Manning's support argument forces each
cycle meeting the old orbit to add at most one new point. -/
theorem eq_of_sameCycle_of_minimal_outsideCyclePoints {X : Type*}
    [Fintype X] [DecidableEq X] {g : Perm X} {S : Finset X} {p q : ℕ}
    (hp : p.Prime) (hg : orderOf g = p) (hmotion : g.support.card ≤ p * q)
    (hcard : q < S.card)
    (hmin : ∀ u : ℕ, 0 < u → u < p → (S ∩ S.map (g ^ u).toEmbedding).Nonempty →
      (outsideCyclePoints g S).card ≤ ((S.map (g ^ u).toEmbedding) \ S).card)
    {a b : X} (ha : a ∈ outsideCyclePoints g S) (hb : b ∈ outsideCyclePoints g S)
    (hab : g.SameCycle a b) : a = b := by
  by_contra hne
  obtain ⟨u, hup, hu⟩ := hab.exists_pow_eq'
  rw [hg] at hup
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun he => hne (by simpa [he] using hu)
  have haft : (g ^ u) a ∈ outsideCyclePoints g S := hu.symm ▸ hb
  have hanot : a ∉ S := (mem_outsideCyclePoints_iff.mp ha).1
  have hlt := card_map_pow_sdiff_lt_of_outside_to_outside hanot haft
  have hn : ¬ (S ∩ S.map (g ^ u).toEmbedding).Nonempty := fun h =>
    (not_le_of_gt hlt) (hmin u hu0 hup h)
  have hsubset : S ⊆ g.support := by
    intro x hx
    apply mem_support.mpr
    intro hfix
    have hfixu := pow_apply_eq_self_of_apply_eq_self hfix u
    exact hn ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_map.mpr ⟨x, hx, hfixu⟩⟩⟩
  obtain ⟨x, hx, y, hy, hxy, hcycle⟩ :=
    exists_distinct_sameCycle_of_card_gt hp hg hmotion hsubset hcard
  obtain ⟨v, hvp, hv⟩ := hcycle.exists_pow_eq'
  rw [hg] at hvp
  have hv0 : 0 < v := Nat.pos_of_ne_zero fun he => hxy (by simpa [he] using hv)
  have hyes : (S ∩ S.map (g ^ v).toEmbedding).Nonempty :=
    ⟨y, Finset.mem_inter.mpr ⟨hy, Finset.mem_map.mpr ⟨x, hx, hv⟩⟩⟩
  have hnew (z : X) (hz : z ∈ S) : (g ^ u) z ∈ outsideCyclePoints g S := by
    apply mem_outsideCyclePoints_iff.mpr
    refine ⟨?_, z, hz, SameCycle.rfl.pow_left⟩
    intro hin
    exact hn ⟨(g ^ u) z, Finset.mem_inter.mpr ⟨hin, Finset.mem_map.mpr ⟨z, hz, rfl⟩⟩⟩
  have hvxy : (g ^ v) ((g ^ u) x) = (g ^ u) y := by
    rw [← mul_apply, ← pow_add, Nat.add_comm v u, pow_add, mul_apply, hv]
  have hfresh : (g ^ v) ((g ^ u) x) ∈ outsideCyclePoints g S := by
    rw [hvxy]
    exact hnew y hy
  have hlt' := card_map_pow_sdiff_lt_of_outside_to_outside
    ((mem_outsideCyclePoints_iff.mp (hnew x hx)).1) hfresh
  exact (not_le_of_gt hlt') (hmin v hv0 hvp hyes)

/-- If no allowed cycle joins an old orbit to other moved points, conjugating
its generators gives the comparison for a move minimizing new points. -/
theorem card_outsideCyclePoints_le_card_map_sdiff_of_no_bridge {X : Type*}
    [Fintype X] [DecidableEq X] {A B : Set (Perm X)} (hBA : B ⊆ A)
    (hconj : ∀ g ∈ Subgroup.closure A, ∀ b ∈ A, g * b * g⁻¹ ∈ A)
    {S : Finset X} {x : X} (hS : orbit (Subgroup.closure B) x = (S : Set X))
    (hbridge : ∀ g ∈ A, ∀ y ∈ S, ∀ z ∉ S, g.SameCycle y z →
      z ∈ fixedPoints (Subgroup.closure B) X)
    {g : Perm X} (hg : g ∈ A) {p : ℕ} (hp : p.Prime) (hord : orderOf g = p)
    (hn : (outsideCyclePoints g S).Nonempty)
    (hmin : ∀ b ∈ A, (outsideCyclePoints b S).Nonempty →
      (outsideCyclePoints g S).card ≤ (outsideCyclePoints b S).card)
    {u : ℕ} (hu : 0 < u) (hup : u < p) (hoverlap : (S ∩ S.map (g ^ u).toEmbedding).Nonempty) :
    (outsideCyclePoints g S).card ≤ ((S.map (g ^ u).toEmbedding) \ S).card := by
  classical
  let σ := g ^ u
  let R := S.map σ.toEmbedding
  have hσ : σ ∈ Subgroup.closure A := (Subgroup.closure A).pow_mem (Subgroup.subset_closure hg) u
  have hR : ¬ R ⊆ S := by
    intro h
    have hσS : σ ∈ stabilizer (Perm X) (S : Set X) := by
      apply (mem_stabilizer_set' (S : Set X).toFinite).mpr
      intro z hz
      exact h (Finset.mem_map.mpr ⟨z, hz, rfl⟩)
    obtain ⟨z, hz⟩ := hn
    obtain ⟨hzS, y, hy, hzy⟩ := mem_outsideCyclePoints_iff.mp hz
    obtain ⟨j, hj⟩ := (sameCycle_pow_iff_of_prime_order hp hord hu hup).mpr hzy.symm
    have hjS := (stabilizer (Perm X) (S : Set X)).zpow_mem hσS j
    have hz' := (mem_stabilizer_set' (S : Set X).toFinite).mp hjS hy
    change (σ ^ j) y ∈ S at hz'
    rw [hj] at hz'
    exact hzS hz'
  obtain ⟨z, hzR, hzS⟩ := Finset.not_subset.mp hR
  obtain ⟨y, hy⟩ := hoverlap
  have hyS := (Finset.mem_inter.mp hy).1
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).2
  obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hzR
  let C : Set (Perm X) := (MulAut.conj σ) '' B
  have hC : (Subgroup.closure B).map (MulAut.conj σ).toMonoidHom = Subgroup.closure C := by
    rw [MonoidHom.map_closure]
    rfl
  have hzy : z' ∈ orbit (Subgroup.closure B) y' := by
    have hyx : y' ∈ orbit (Subgroup.closure B) x := by rw [hS]; exact hy'
    rw [orbit_eq_iff.mpr hyx, hS]
    exact hz'
  obtain ⟨b, hb⟩ := mem_orbit_iff.mp hzy
  have hbC : σ * b.val * σ⁻¹ ∈ Subgroup.closure C := by
    rw [← hC]
    exact ⟨b.val, b.property, rfl⟩
  have hzC : σ z' ∈ orbit (Subgroup.closure C) (σ y') := by
    refine mem_orbit_iff.mpr ⟨⟨σ * b.val * σ⁻¹, hbC⟩, ?_⟩
    change (σ * b.val * σ⁻¹) (σ y') = σ z'
    change b.val y' = z' at hb
    have hi : σ⁻¹ (σ y') = y' := σ.symm_apply_apply y'
    simp only [mul_apply, hi, hb]
  obtain ⟨f, hf, w, hw, hfw⟩ := exists_generator_moves_outside_of_mem_orbit
    (show σ y' ∈ (S : Set X) from hyS) (show σ z' ∉ (S : Set X) from hzS) hzC
  obtain ⟨a, ha, rfl⟩ := hf
  have hca : σ * a * σ⁻¹ ∈ A := hconj σ hσ a (hBA ha)
  have hnew : (outsideCyclePoints (σ * a * σ⁻¹) S).Nonempty :=
    ⟨(σ * a * σ⁻¹) w, mem_outsideCyclePoints_iff.mpr
      ⟨hfw, w, hw, sameCycle_apply_left.mpr SameCycle.rfl⟩⟩
  apply (hmin _ hca hnew).trans
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hrS, v, hv, hrv⟩ := mem_outsideCyclePoints_iff.mp hr
  have hrv' := sameCycle_conj.mp hrv
  let v' := σ⁻¹ v
  have hv' : v' ∈ S := by
    by_contra hvnot
    have hvcycle : g.SameCycle v v' := by
      have he : σ v' = v := σ.apply_symm_apply v
      rw [← he]
      exact SameCycle.rfl.pow_left
    have hvfixed := mem_fixedPoints.mp (hbridge g hg v hv v' hvnot hvcycle)
      ⟨a, Subgroup.subset_closure ha⟩
    have he : σ⁻¹ r = v' := hrv'.eq_of_right hvfixed
    rw [(σ⁻¹).injective he] at hrS
    exact hrS hv
  have hr' : σ⁻¹ r ∈ S := by
    obtain ⟨j, hj⟩ := hrv'.symm
    have hnH : a ^ j ∈ Subgroup.closure B :=
      (Subgroup.closure B).zpow_mem (Subgroup.subset_closure ha) j
    have hvH : v' ∈ orbit (Subgroup.closure B) x := by rw [hS]; exact hv'
    have hrH := mapsTo_smul_orbit (⟨a ^ j, hnH⟩ : Subgroup.closure B) x hvH
    change (a ^ j) v' ∈ orbit (Subgroup.closure B) x at hrH
    rwa [hj, hS] at hrH
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨σ⁻¹ r, hr', σ.apply_symm_apply r⟩, hrS⟩

/-- A set with at most one new point on each cycle has at most as many new
points as the permutation has nontrivial cycles. -/
theorem card_outsideCyclePoints_le_cycle_count {X : Type*}
    [Fintype X] [DecidableEq X] {g : Perm X} {S : Finset X}
    (huniq : ∀ x ∈ outsideCyclePoints g S, ∀ y ∈ outsideCyclePoints g S,
      g.SameCycle x y → x = y) :
    (outsideCyclePoints g S).card ≤ g.cycleFactorsFinset.card := by
  classical
  have hmem (x : outsideCyclePoints g S) : x.val ∈ g.support := by
    obtain ⟨hx, y, hy, hxy⟩ := mem_outsideCyclePoints_iff.mp x.property
    apply mem_support.mpr
    intro hfix
    exact hx (hxy.eq_of_left hfix ▸ hy)
  let f (x : outsideCyclePoints g S) : g.cycleFactorsFinset :=
    ⟨g.cycleOf x.val, cycleOf_mem_cycleFactorsFinset_iff.mpr (hmem x)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact huniq x.val x.property y.val y.property
      ((sameCycle_iff_cycleOf_eq_of_mem_support (hmem x) (hmem y)).mpr (congrArg Subtype.val hxy))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective f hf

/-- With an outside point unique in its mixed cycle, every nonidentity
power sends it to the old set. -/
theorem pow_mem_of_unique_outsideCyclePoint {X : Type*}
    [Fintype X] [DecidableEq X] {g : Perm X} {S : Finset X}
    (huniq : ∀ x ∈ outsideCyclePoints g S, ∀ y ∈ outsideCyclePoints g S,
      g.SameCycle x y → x = y)
    {p k : ℕ} (hp : p.Prime) (hg : orderOf g = p) (hk : 0 < k) (hkp : k < p)
    {x : X} (hx : x ∈ outsideCyclePoints g S) :
    (g ^ k) x ∈ S := by
  obtain ⟨hxS, y, hy, hxy⟩ := mem_outsideCyclePoints_iff.mp hx
  by_contra hnot
  have hmem : (g ^ k) x ∈ outsideCyclePoints g S :=
    mem_outsideCyclePoints_iff.mpr ⟨hnot, y, hy, hxy.pow_left⟩
  have hfix : (g ^ k) x = x :=
    huniq _ hmem x hx (SameCycle.rfl.pow_left)
  have he : x = y :=
    ((sameCycle_pow_iff_of_prime_order hp hg hk hkp).mpr hxy).eq_of_left hfix
  rw [he] at hxS
  exact hxS hy

/-- If there are fewer points on mixed cycles outside a set than in it,
every power maps some point of that set back into the set. -/
theorem exists_pow_mem_of_card_outsideCyclePoints_lt {X : Type*}
    [Fintype X] [DecidableEq X] {g : Perm X} {S : Finset X}
    (hcard : (outsideCyclePoints g S).card < S.card) (k : ℕ) :
    ∃ x ∈ S, (g ^ k) x ∈ S := by
  by_contra! h
  have hsub : S.map (g ^ k).toEmbedding ⊆ outsideCyclePoints g S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    exact mem_outsideCyclePoints_iff.mpr ⟨h x hx, x, hx, SameCycle.rfl.pow_left⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  exact (not_le_of_gt hcard) hle

/-- More points than the number of nontrivial cycles guarantee that some
nonidentity power sends a point of the set back into it. -/
theorem exists_nonzero_pow_mem_of_card_gt {X : Type*}
    [Fintype X] [DecidableEq X] {g : Perm X} {p q : ℕ}
    (hp : p.Prime) (hg : orderOf g = p) (hmotion : g.support.card ≤ p * q)
    {S : Finset X} (hcard : q < S.card) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ ∃ x ∈ S, (g ^ k) x ∈ S := by
  by_cases hS : S ⊆ g.support
  · obtain ⟨x, hx, y, hy, hxy, hcycle⟩ :=
      exists_distinct_sameCycle_of_card_gt hp hg hmotion hS hcard
    obtain ⟨k, hkp, hky⟩ := hcycle.exists_pow_eq'
    rw [hg] at hkp
    have hk : 0 < k := Nat.pos_of_ne_zero fun he => hxy (by simpa [he] using hky)
    exact ⟨k, hk, hkp, x, hx, hky.symm ▸ hy⟩
  · obtain ⟨x, hx, hnot⟩ := Finset.not_subset.mp hS
    exact ⟨1, Nat.one_pos, hp.one_lt, x, hx, by simpa [notMem_support.mp hnot] using hx⟩

/-- Every nontrivial orbit of a group generated by order-`p` permutations
contains a full `p`-cycle of a generator. -/
theorem prime_le_card_orbit_of_prime_generators {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {p : ℕ} (hp : p.Prime)
    (horder : ∀ a ∈ A, orderOf a = p) {x : X}
    (hx : x ∉ fixedPoints (Subgroup.closure A) X) :
    p ≤ Nat.card (orbit (Subgroup.closure A) x) := by
  classical
  have hx' : ∃ a : Subgroup.closure A, a • x ≠ x := by
    simpa [mem_fixedPoints] using hx
  obtain ⟨a, ha⟩ := hx'
  obtain ⟨b, hb, y, hy, hby⟩ := exists_generator_moves_outside_of_mem_orbit
    (S := ({x} : Set X)) (Set.mem_singleton x) (Set.mem_singleton_iff.not.mpr ha)
    (mem_orbit_iff.mpr ⟨a, rfl⟩)
  have hyx := Set.mem_singleton_iff.mp hy
  subst y
  have hmove : b x ≠ x := Set.mem_singleton_iff.not.mp hby
  let c := b.cycleOf x
  have hc : c.IsCycle := isCycle_cycleOf b hmove
  have hcdvd : orderOf c ∣ p := (horder b hb) ▸ orderOf_cycleOf_dvd_orderOf b x
  have hcorder : orderOf c = p :=
    (hp.eq_one_or_self_of_dvd _ hcdvd).resolve_left (orderOf_eq_one_iff.not.mpr hc.ne_one)
  have hcard : c.support.card = p := hc.orderOf.symm.trans hcorder
  have hsubset : (c.support : Set X) ⊆ orbit (Subgroup.closure A) x := by
    intro z hz
    have hs := (mem_support_cycleOf_iff.mp hz).1
    obtain ⟨j, hj⟩ := hs
    let g : Subgroup.closure A :=
      ⟨b ^ j, (Subgroup.closure A).zpow_mem (Subgroup.subset_closure hb) j⟩
    exact mem_orbit_iff.mpr ⟨g, hj⟩
  rw [← hcard, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective (Set.inclusion hsubset) (Set.inclusion_injective hsubset)

private theorem fixed_of_sameCycle_of_single_fresh_point {X : Type*}
    [Fintype X] [DecidableEq X] {A B : Set (Perm X)} (hBA : B ⊆ A)
    (hconj : ∀ g ∈ Subgroup.closure A, ∀ b ∈ A, g * b * g⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    {g : Perm X} (hg : g ∈ A) {S : Finset X} {x : X}
    (hS : orbit (Subgroup.closure B) x = (S : Set X))
    (huniq : ∀ a ∈ outsideCyclePoints g S, ∀ b ∈ outsideCyclePoints g S,
      g.SameCycle a b → a = b)
    (hsmall : (outsideCyclePoints g S).card < S.card)
    (hbridge : ∀ f ∈ A, ∀ a ∈ S, ∀ b ∉ S, f.SameCycle a b →
      b ∈ fixedPoints (Subgroup.closure B) X)
    {H : Subgroup (Perm X)}
    (hcarry : ∀ b ∉ fixedPoints H X, ∃ k < p, (g ^ k) b ∉ fixedPoints (Subgroup.closure B) X)
    {f : Perm X} (hf : f ∈ A) {a b : X}
    (ha : a ∈ S ∪ outsideCyclePoints g S) (hb : b ∉ S ∪ outsideCyclePoints g S)
    (hab : f.SameCycle a b) :
    b ∈ fixedPoints H X := by
  classical
  by_contra hbm
  have hbS : b ∉ S := fun h => hb (Finset.mem_union_left _ h)
  have hgorder := (hmotion g hg).1
  have hfix (v : X) (hv : v ∈ outsideCyclePoints g S) :
      v ∈ fixedPoints (Subgroup.closure B) X := by
    obtain ⟨hvS, y, hy, hvy⟩ := mem_outsideCyclePoints_iff.mp hv
    exact hbridge g hg y hy v hvS hvy.symm
  have hcontra {c : Perm X} (hc : c ∈ Subgroup.closure A)
      (hcA : c a ∈ S) (hcB : c b ∉ S)
      (hcM : c b ∉ fixedPoints (Subgroup.closure B) X) : False :=
    hcM (hbridge _ (hconj c hc f hf) _ hcA _ hcB hab.conj)
  have hpow (k : ℕ) : g ^ k ∈ Subgroup.closure A :=
    (Subgroup.closure A).pow_mem (Subgroup.subset_closure hg) k
  have hmul (k : ℕ) (c : Subgroup.closure B) :
      g ^ k * c.val ∈ Subgroup.closure A :=
    (Subgroup.closure A).mul_mem (hpow k) (Subgroup.closure_mono hBA c.property)
  by_cases hbm' : b ∈ fixedPoints (Subgroup.closure B) X
  · obtain ⟨k, hkp, hkb⟩ := hcarry b hbm
    have hk : 0 < k := Nat.pos_of_ne_zero fun he => hkb (by simpa [he] using hbm')
    have hkbS : (g ^ k) b ∉ S := by
      intro he
      exact hb (Finset.mem_union_right _ (mem_outsideCyclePoints_iff.mpr
        ⟨hbS, (g ^ k) b, he, SameCycle.rfl.pow_right⟩))
    rcases Finset.mem_union.mp ha with haS | haE
    · obtain ⟨t, ht, hkt⟩ := exists_pow_mem_of_card_outsideCyclePoints_lt hsmall k
      have haH : a ∈ orbit (Subgroup.closure B) x := by rw [hS]; exact haS
      have htH : t ∈ orbit (Subgroup.closure B) a := by rw [orbit_eq_iff.mpr haH, hS]; exact ht
      obtain ⟨c, hc⟩ := mem_orbit_iff.mp htH
      change c.val a = t at hc
      have hcb : c.val b = b := mem_fixedPoints.mp hbm' c
      exact hcontra (hmul k c) (by rw [mul_apply, hc]; exact hkt)
        (by rw [mul_apply, hcb]; exact hkbS) (by rw [mul_apply, hcb]; exact hkb)
    · exact hcontra (hpow k) (pow_mem_of_unique_outsideCyclePoint huniq hp hgorder hk hkp haE)
        hkbS hkb
  · rcases Finset.mem_union.mp ha with haS | haE
    · exact hbm' (hbridge f hf a haS b hbS hab)
    · let T := (orbit (Subgroup.closure B) b).toFinite.toFinset
      have hT : (T : Set X) = orbit (Subgroup.closure B) b := Set.Finite.coe_toFinset _
      have hTcard : q < T.card := by
        rw [← Set.ncard_coe_finset, hT, ← Nat.card_coe_set_eq]
        exact hqp.trans_le (prime_le_card_orbit_of_prime_generators hp
          (fun c hc => (hmotion c (hBA hc)).1) hbm')
      obtain ⟨k, hk, hkp, t, ht, hkt⟩ :=
        exists_nonzero_pow_mem_of_card_gt hp hgorder (hmotion g hg).2 hTcard
      have htH : t ∈ orbit (Subgroup.closure B) b := hT ▸ ht
      have hktH : (g ^ k) t ∈ orbit (Subgroup.closure B) b := hT ▸ hkt
      obtain ⟨c, hc⟩ := mem_orbit_iff.mp htH
      change c.val b = t at hc
      have hca : c.val a = a := mem_fixedPoints.mp (hfix a haE) c
      have hktS : (g ^ k) t ∉ S := by
        intro hz
        have hzH : (g ^ k) t ∈ orbit (Subgroup.closure B) x := by rw [hS]; exact hz
        have he := (orbit_eq_iff.mpr hktH).symm.trans (orbit_eq_iff.mpr hzH)
        apply hbS
        rw [← Finset.mem_coe, ← hS, ← he]
        exact mem_orbit_self b
      have hktM : (g ^ k) t ∉ fixedPoints (Subgroup.closure B) X := by
        intro hz
        have hz' := mem_fixedPoints'.mp hz b (by rw [orbit_eq_iff.mpr hktH]; exact mem_orbit_self b)
        rw [← hz'] at hz
        exact hbm' hz
      exact hcontra (hmul k c)
        (by rw [mul_apply, hca]; exact pow_mem_of_unique_outsideCyclePoint huniq hp hgorder hk hkp haE)
        (by rw [mul_apply, hc]; exact hktS) (by rw [mul_apply, hc]; exact hktM)

/-- The orbit obtained by adjoining an element cannot contain other old
orbits if all its mixed-cycle points were formerly fixed. -/
theorem orbit_closure_union_singleton_eq_of_no_bridge {X : Type*}
    [Fintype X] [DecidableEq X] {B : Set (Perm X)} {g : Perm X} {S : Finset X}
    {x : X} (hS : orbit (Subgroup.closure B) x = (S : Set X))
    (hfix : ∀ y ∈ outsideCyclePoints g S, y ∈ fixedPoints (Subgroup.closure B) X) :
    orbit (Subgroup.closure (B ∪ {g})) x = (↑(S ∪ outsideCyclePoints g S) : Set X) := by
  let K := Subgroup.closure (B ∪ {g})
  let D := S ∪ outsideCyclePoints g S
  have hD (y : X) : y ∈ D ↔ ∃ z ∈ S, g.SameCycle y z := by
    constructor
    · intro hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact ⟨y, hy, SameCycle.rfl⟩
      · exact (mem_outsideCyclePoints_iff.mp hy).2
    · rintro ⟨z, hz, hyz⟩
      by_cases hy : y ∈ S
      · exact Finset.mem_union_left _ hy
      · exact Finset.mem_union_right _ (mem_outsideCyclePoints_iff.mpr ⟨hy, z, hz, hyz⟩)
  have hKD : K ≤ stabilizer (Perm X) (D : Set X) := by
    change Subgroup.closure (B ∪ {g}) ≤ _
    rw [Subgroup.closure_le]
    intro a ha
    apply (mem_stabilizer_set' (D : Set X).toFinite).mpr
    intro y hy
    rcases ha with ha | ha
    · let b : Subgroup.closure B := ⟨a, Subgroup.subset_closure ha⟩
      rcases Finset.mem_union.mp hy with hyS | hyE
      · refine Finset.mem_union_left _ ?_
        have hyH : y ∈ orbit (Subgroup.closure B) x := by rw [hS]; exact hyS
        have hay := mapsTo_smul_orbit b x hyH
        rwa [hS] at hay
      · have hay : a y = y := mem_fixedPoints.mp (hfix y hyE) b
        change a y ∈ D
        rwa [hay]
    · obtain rfl := Set.mem_singleton_iff.mp ha
      obtain ⟨z, hz, hyz⟩ := (hD y).mp hy
      exact (hD _).mpr ⟨z, hz, sameCycle_apply_left.mpr hyz⟩
  apply Set.Subset.antisymm
  · rintro y ⟨a, rfl⟩
    have hxS : x ∈ (S : Set X) := by rw [← hS]; exact mem_orbit_self x
    exact (mem_stabilizer_set' (D : Set X).toFinite).mp (hKD a.property)
      (Finset.mem_union_left _ hxS)
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := (hD y).mp hy
    have hzH : z ∈ orbit (Subgroup.closure B) x := by rw [hS]; exact hz
    obtain ⟨b, hb⟩ := mem_orbit_iff.mp hzH
    have hbK : b.val ∈ K := Subgroup.closure_mono Set.subset_union_left b.property
    have hgK : g ∈ K := Subgroup.subset_closure (Or.inr (Set.mem_singleton g))
    obtain ⟨j, hj⟩ := hyz.symm
    let a : K := ⟨g ^ j * b.val, K.mul_mem (K.zpow_mem hgK j) hbK⟩
    exact mem_orbit_iff.mpr ⟨a, by
      change (g ^ j * b.val) x = y
      rw [mul_apply, show b.val x = z from hb, hj]⟩

private theorem exists_conjugate_extension_of_orbit {X : Type*}
    [Fintype X] [DecidableEq X] {A B : Set (Perm X)} (hBA : B ⊆ A)
    (hconj : ∀ g ∈ Subgroup.closure A, ∀ b ∈ A, g * b * g⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    {g : Perm X} (hg : g ∈ A) {S : Finset X} {x : X}
    (hS : orbit (Subgroup.closure B) x = (S : Set X)) (hx : p ≤ S.card)
    (hfix : ∀ a ∈ outsideCyclePoints g S, a ∈ fixedPoints (Subgroup.closure B) X) :
    ∃ C : Set (Perm X), B ⊆ C ∧ C ⊆ A ∧
      orbit (Subgroup.closure C) x = (↑(S ∪ outsideCyclePoints g S) : Set X) ∧
      ∀ b ∉ fixedPoints (Subgroup.closure C) X,
        ∃ k < p, (g ^ k) b ∉ fixedPoints (Subgroup.closure B) X := by
  classical
  let K := Subgroup.closure (B ∪ {g})
  let B' := K.subtype ⁻¹' B
  let N := Subgroup.normalClosure B'
  let C := K.subtype '' Group.conjugatesOfSet B'
  let D := S ∪ outsideCyclePoints g S
  have hK : K ≤ Subgroup.closure A :=
    Subgroup.closure_mono (Set.union_subset hBA (Set.singleton_subset_iff.mpr hg))
  have hBK : B ⊆ K := fun _ h => Subgroup.subset_closure (Or.inl h)
  have hgK : g ∈ K := Subgroup.subset_closure (Or.inr (Set.mem_singleton g))
  have hBC : B ⊆ C := by
    intro b hb
    exact ⟨⟨b, hBK hb⟩, Group.subset_conjugatesOfSet hb, rfl⟩
  have hCA : C ⊆ A := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    exact hconj c.val (hK c.property) b.val (hBA hb)
  have hNC : N.map K.subtype = Subgroup.closure C := by
    change (Subgroup.closure (Group.conjugatesOfSet B')).map K.subtype = _
    rw [MonoidHom.map_closure]
  have hNorb (y : X) : orbit (Subgroup.closure C) y = orbit N y := by
    rw [← hNC]
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb, hab⟩ := Subgroup.mem_map.mp a.property
      exact mem_orbit_iff.mpr ⟨⟨b, hb⟩, congrArg (fun s : Perm X => s y) hab⟩
    · rintro ⟨a, rfl⟩
      exact mem_orbit_iff.mpr ⟨⟨a.val.val, ⟨a.val, a.property, rfl⟩⟩, rfl⟩
  have hxN : p ≤ Nat.card (orbit N x) := by
    have hsub : (S : Set X) ⊆ orbit N x := by
      rw [← hNorb, ← hS]
      rintro z ⟨a, rfl⟩
      exact mem_orbit_iff.mpr ⟨⟨a.val, Subgroup.closure_mono hBC a.property⟩, rfl⟩
    apply hx.trans
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hNK : orbit N x = orbit K x :=
    orbit_eq_of_normal_of_prime_generator_support rfl hp (fun a ha => by
      have ha' : a ∈ A := (Set.union_subset hBA (Set.singleton_subset_iff.mpr hg)) ha
      refine ⟨(hmotion a ha').1, (hmotion a ha').2.trans_lt ?_⟩
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left hqp hp.pos) N x hxN
  have hKorb : orbit K x = (D : Set X) := orbit_closure_union_singleton_eq_of_no_bridge hS hfix
  refine ⟨C, hBC, hCA, (hNorb x).trans (hNK.trans hKorb), ?_⟩
  intro y hy
  by_contra! hnone
  let Y : Set X := {z | g.SameCycle y z}
  have hYK : K ≤ stabilizer (Perm X) Y := by
    change Subgroup.closure (B ∪ {g}) ≤ _
    rw [Subgroup.closure_le]
    intro a ha
    apply (mem_stabilizer_set' Y.toFinite).mpr
    intro z hz
    rcases ha with ha | ha
    · obtain ⟨j, hj, haj⟩ := (show g.SameCycle y z from hz).exists_pow_eq'
      rw [(hmotion g hg).1] at hj
      have hfixa : a z = z := by
        rw [← haj]
        exact mem_fixedPoints.mp (hnone j hj) ⟨a, Subgroup.subset_closure ha⟩
      change g.SameCycle y (a z)
      rwa [hfixa]
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact sameCycle_apply_right.mpr hz
  have hCy : Subgroup.closure C ≤ stabilizer (Perm X) y := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    have hy' : c.val⁻¹ y ∈ Y :=
      (mem_stabilizer_set' Y.toFinite).mp (hYK (c⁻¹).property)
        (show y ∈ Y from SameCycle.rfl)
    obtain ⟨j, hj, hb'⟩ := (show g.SameCycle y (c.val⁻¹ y) from hy').exists_pow_eq'
    rw [(hmotion g hg).1] at hj
    have hfixb : b.val (c.val⁻¹ y) = c.val⁻¹ y := by
      rw [← hb']
      exact mem_fixedPoints.mp (hnone j hj) ⟨b.val, Subgroup.subset_closure hb⟩
    apply mem_stabilizer_iff.mpr
    change (c.val * b.val * c.val⁻¹) y = y
    rw [mul_apply, mul_apply, hfixb]
    exact c.val.apply_symm_apply y
  exact hy (mem_fixedPoints.mpr fun a => mem_stabilizer_iff.mp (hCy a.property))

/-- Manning's first orbit-merging lemma. If two nontrivial smaller orbits
lie in one ambient orbit, an allowed prime-order permutation has a cycle
joining the first orbit to a different nontrivial smaller orbit. -/
theorem exists_prime_generator_bridges_orbits {X : Type*}
    [Fintype X] [DecidableEq X] {A B : Set (Perm X)} (hBA : B ⊆ A)
    (hconj : ∀ g ∈ Subgroup.closure A, ∀ b ∈ A, g * b * g⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    {x y : X} (hx : x ∉ fixedPoints (Subgroup.closure B) X)
    (hy : y ∉ fixedPoints (Subgroup.closure B) X)
    (hyA : y ∈ orbit (Subgroup.closure A) x) (hyB : y ∉ orbit (Subgroup.closure B) x) :
    ∃ g ∈ A, ∃ a ∈ orbit (Subgroup.closure B) x,
      ∃ b ∉ orbit (Subgroup.closure B) x,
        b ∉ fixedPoints (Subgroup.closure B) X ∧ g.SameCycle a b := by
  classical
  by_contra! hno
  let P (n : ℕ) := ∃ C : Set (Perm X), B ⊆ C ∧ C ⊆ A ∧
    y ∉ orbit (Subgroup.closure C) x ∧
    (∀ g ∈ A, ∀ a ∈ orbit (Subgroup.closure C) x, ∀ b ∉ orbit (Subgroup.closure C) x,
      g.SameCycle a b → b ∈ fixedPoints (Subgroup.closure C) X) ∧
    Fintype.card X - Nat.card (orbit (Subgroup.closure C) x) = n
  have he : ∃ n, P n := ⟨_, B, Set.Subset.rfl, hBA, hyB,
    fun g hg a ha b hb hcycle => by
      by_contra hmov
      exact hno g hg a ha b hb hmov hcycle, rfl⟩
  obtain ⟨C, hBC, hCA, hyC, hbridgeC, hcardC⟩ := Nat.find_spec he
  let S := (orbit (Subgroup.closure C) x).toFinite.toFinset
  have hS : orbit (Subgroup.closure C) x = (S : Set X) := (Set.Finite.coe_toFinset _).symm
  have hbridge : ∀ g ∈ A, ∀ a ∈ S, ∀ b ∉ S, g.SameCycle a b →
      b ∈ fixedPoints (Subgroup.closure C) X := by
    simpa only [hS, Finset.mem_coe] using hbridgeC
  have hxC : x ∉ fixedPoints (Subgroup.closure C) X := by
    intro h
    exact hx (mem_fixedPoints.mpr fun a =>
      mem_fixedPoints.mp h ⟨a.val, Subgroup.closure_mono hBC a.property⟩)
  have hpS : p ≤ S.card := by
    have h := prime_le_card_orbit_of_prime_generators hp
      (fun a ha => (hmotion a (hCA ha)).1) hxC
    simpa only [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset] using h
  have hxS : x ∈ (S : Set X) := by rw [← hS]; exact mem_orbit_self x
  have hyS : y ∉ (S : Set X) := hS ▸ hyC
  obtain ⟨g₀, hg₀, a₀, ha₀, hga₀⟩ := exists_generator_moves_outside_of_mem_orbit hxS hyS hyA
  let R (n : ℕ) := ∃ g ∈ A, (outsideCyclePoints g S).Nonempty ∧ (outsideCyclePoints g S).card = n
  have hr : ∃ n, R n := ⟨_, g₀, hg₀, ⟨g₀ a₀, mem_outsideCyclePoints_iff.mpr
    ⟨hga₀, a₀, ha₀, sameCycle_apply_left.mpr SameCycle.rfl⟩⟩, rfl⟩
  obtain ⟨g, hg, hgn, hgcard⟩ := Nat.find_spec hr
  have hgmin (b : Perm X) (hb : b ∈ A) (hbn : (outsideCyclePoints b S).Nonempty) :
      (outsideCyclePoints g S).card ≤ (outsideCyclePoints b S).card := by
    rw [hgcard]
    exact Nat.find_min' hr ⟨b, hb, hbn, rfl⟩
  have hgunique : ∀ a ∈ outsideCyclePoints g S, ∀ b ∈ outsideCyclePoints g S,
      g.SameCycle a b → a = b := by
    intro a ha b hb hab
    exact eq_of_sameCycle_of_minimal_outsideCyclePoints hp (hmotion g hg).1 (hmotion g hg).2
      (hqp.trans_le hpS) (fun k hk hkp hnon =>
        card_outsideCyclePoints_le_card_map_sdiff_of_no_bridge hCA hconj hS hbridge hg hp
          (hmotion g hg).1 hgn hgmin hk hkp hnon) ha hb hab
  have hsmall : (outsideCyclePoints g S).card < S.card := by
    have hq : g.cycleFactorsFinset.card ≤ q := Nat.le_of_mul_le_mul_left (by
      rw [prime_mul_card_cycleFactorsFinset_eq_support hp (hmotion g hg).1]
      exact (hmotion g hg).2) hp.pos
    exact ((card_outsideCyclePoints_le_cycle_count hgunique).trans hq).trans_lt (hqp.trans_le hpS)
  have hefix (a : X) (ha : a ∈ outsideCyclePoints g S) :
      a ∈ fixedPoints (Subgroup.closure C) X := by
    obtain ⟨haS, b, hb, hab⟩ := mem_outsideCyclePoints_iff.mp ha
    exact hbridge g hg b hb a haS hab.symm
  obtain ⟨D, hCD, hDA, hD, hcarry⟩ :=
    exists_conjugate_extension_of_orbit hCA hconj hp hqp hmotion hg hS hpS hefix
  have hyD : y ∉ orbit (Subgroup.closure D) x := by
    intro hyD
    rw [hD] at hyD
    rcases Finset.mem_union.mp hyD with hyS' | hyF
    · exact hyS hyS'
    · exact hy (mem_fixedPoints.mpr fun a =>
        mem_fixedPoints.mp (hefix y hyF) ⟨a.val, Subgroup.closure_mono hBC a.property⟩)
  have hbridgeD (f : Perm X) (hf : f ∈ A)
      (a : X) (ha : a ∈ orbit (Subgroup.closure D) x)
      (b : X) (hb : b ∉ orbit (Subgroup.closure D) x) (hab : f.SameCycle a b) :
      b ∈ fixedPoints (Subgroup.closure D) X := by
    rw [hD] at ha hb
    exact fixed_of_sameCycle_of_single_fresh_point hCA hconj hp hqp hmotion hg hS hgunique
      hsmall hbridge hcarry hf ha hb hab
  have hmin := Nat.find_min' he (show P (Fintype.card X - Nat.card (orbit (Subgroup.closure D) x))
    from ⟨D, hBC.trans hCD, hDA, hyD, hbridgeD, rfl⟩)
  have hlt : Nat.card (orbit (Subgroup.closure C) x) < Nat.card (orbit (Subgroup.closure D) x) := by
    rw [hS, hD, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro heq
    obtain ⟨a, ha⟩ := hgn
    exact (mem_outsideCyclePoints_iff.mp ha).1 (heq.symm ▸ Finset.mem_union_right S ha)
  have hle : Nat.card (orbit (Subgroup.closure D) x) ≤ Fintype.card X := by
    rw [hD, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact Finset.card_le_univ _
  omega

end Erdos1163

/-- info: 'Erdos1163.sameCycle_pow_iff_of_prime_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.sameCycle_pow_iff_of_prime_order

/-- info: 'Erdos1163.prime_mul_card_cycleFactorsFinset_eq_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.prime_mul_card_cycleFactorsFinset_eq_support

/-- info: 'Erdos1163.exists_distinct_sameCycle_of_card_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_distinct_sameCycle_of_card_gt

/-- info: 'Erdos1163.eq_of_sameCycle_of_minimal_outsideCyclePoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.eq_of_sameCycle_of_minimal_outsideCyclePoints

/-- info: 'Erdos1163.card_outsideCyclePoints_le_card_map_sdiff_of_no_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.card_outsideCyclePoints_le_card_map_sdiff_of_no_bridge

/-- info: 'Erdos1163.card_outsideCyclePoints_le_cycle_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.card_outsideCyclePoints_le_cycle_count

/-- info: 'Erdos1163.pow_mem_of_unique_outsideCyclePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.pow_mem_of_unique_outsideCyclePoint

/-- info: 'Erdos1163.exists_pow_mem_of_card_outsideCyclePoints_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_pow_mem_of_card_outsideCyclePoints_lt

/-- info: 'Erdos1163.exists_nonzero_pow_mem_of_card_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_nonzero_pow_mem_of_card_gt

/-- info: 'Erdos1163.prime_le_card_orbit_of_prime_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.prime_le_card_orbit_of_prime_generators

/-- info: 'Erdos1163.exists_prime_generator_bridges_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_prime_generator_bridges_orbits

/-- info: 'Erdos1163.orbit_closure_union_singleton_eq_of_no_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.orbit_closure_union_singleton_eq_of_no_bridge

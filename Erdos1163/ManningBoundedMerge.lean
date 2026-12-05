module

public import Erdos1163.ManningMergeSupport

/-!
# Bounded orbit merging

Let a conjugation-stable family consist of permutations of prime order `p > 2`,
each with at most `q < p` nontrivial cycles. If `W` is a union of generator
supports and some generator bridges two nontrivial orbits of `supportGenerated A
W`, then some such bridge moves at most `q` points outside `W`
(`exists_prime_bridge_card_sdiff_le`).
-/

@[expose] public section

namespace Erdos1163

open Equiv Equiv.Perm MulAction
open scoped Pointwise

private theorem not_large_minimal_bridge_of_joined_component_subset {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W : Finset X}
    (hconj : ∀ h ∈ Subgroup.closure A, ∀ a ∈ A, h * a * h⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    {g : Perm X} (hg : g ∈ A)
    (hmin : ∀ a ∈ A, BridgesNontrivialOrbits (supportGenerated A W) a →
      (g.support \ W).card ≤ (a.support \ W).card)
    (hW : ∀ x : X, x ∈ W ↔ x ∉ fixedPoints (supportGenerated A W) X)
    {x y : X} (hx : x ∈ W) (hyx : y ∉ orbit (supportGenerated A W) x)
    (hxy : g.SameCycle x y)
    (hsubset : orbit (supportGeneratedAdjoin A W g) x ⊆ (W : Set X)) :
    (g.support \ W).card ≤ q := by
  classical
  by_contra! hlarge
  let H := supportGenerated A W
  let K := supportGeneratedAdjoin A W g
  let U := orbit K x
  let B := (orbit H x).toFinite.toFinset
  have hB : (B : Set X) = orbit H x := Set.Finite.coe_toFinset _
  have hH : H ≤ K := Subgroup.closure_mono Set.subset_union_left
  have hBsub : (B : Set X) ⊆ U := by
    rw [hB]
    rintro z ⟨a, rfl⟩
    exact mem_orbit_iff.mpr ⟨⟨a.val, hH a.property⟩, rfl⟩
  have hpB : p ≤ B.card := by
    rw [← Set.ncard_coe_finset, hB, ← Nat.card_coe_set_eq]
    apply prime_le_card_orbit_of_prime_generators (A := {a | a ∈ A ∧ a.support ⊆ W}) hp
      (fun a ha => (hmotion a ha.1).1)
    exact (hW x).mp hx
  have hgord := (hmotion g hg).1
  obtain ⟨a, ha, b, hb, hab, habCycle⟩ := exists_distinct_sameCycle_of_card_gt hp hgord
    (hmotion g hg).2 (show g.support \ W ⊆ g.support from Finset.sdiff_subset) hlarge
  obtain ⟨k, hkp, hkab⟩ := habCycle.exists_pow_eq'
  rw [hgord] at hkp
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun he => hab (by simpa [he] using hkab)
  let σ := g ^ k
  have hσK : σ ∈ K := K.pow_mem (Subgroup.subset_closure (Or.inr (Set.mem_singleton _))) k
  let σK : K := ⟨σ, hσK⟩
  have hσU {z : X} (hz : z ∈ U) : σ z ∈ U := mapsTo_smul_orbit σK x hz
  have hσorbit {u v : X} (hu : u ∈ U) (hv : v ∈ U) (huv : v ∈ orbit H u) :
      σ v ∈ orbit H (σ u) := by
    have ha' : (g ^ k) a ∈ g.support \ W := by rwa [hkab]
    have hu' : σ⁻¹ (σ u) ∈ orbit H u := by
      rw [show σ⁻¹ (σ u) = u from σ.symm_apply_apply u]
      exact mem_orbit_self u
    have hv' : σ⁻¹ (σ v) ∈ orbit H u := by
      rwa [show σ⁻¹ (σ v) = v from σ.symm_apply_apply v]
    exact mem_old_orbit_of_mem_translated_orbit_of_minimal_bridge hconj hp hqp
      hmotion hg hmin ha ha' ((hW _).mp (hsubset (hσU hu))) ((hW _).mp (hsubset (hσU hv)))
      hu' hv'
  have hpowOrbit (i : ℕ) {u v : X} (hu : u ∈ U) (hv : v ∈ U) (huv : v ∈ orbit H u) :
      (σ ^ i) v ∈ orbit H ((σ ^ i) u) := by
    induction i with
    | zero => simpa using huv
    | succ i ih =>
      have hσi (w : X) (hw : w ∈ U) : (σ ^ i) w ∈ U := by
        exact mapsTo_smul_orbit (σK ^ i) x hw
      simpa only [pow_succ', mul_apply] using hσorbit (hσi u hu) (hσi v hv) ih
  let C := Subgroup.zpowers σ
  have hBblock : IsBlock C (B : Set X) := by
    rw [isBlock_iff_smul_eq_of_mem]
    intro t u hu htu
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr t.property
    have horbit : orbit H u = orbit H x := orbit_eq_iff.mpr (hB ▸ hu)
    have htorbit : orbit H (t • u) = orbit H x := orbit_eq_iff.mpr (hB ▸ htu)
    let t' : Perm X := t.val
    have hStab : t' ∈ stabilizer (Perm X) (B : Set X) := by
      apply (mem_stabilizer_set' (B : Set X).toFinite).mpr
      intro v hv
      change t.val v ∈ (B : Set X)
      have hvu : v ∈ orbit H u := by rw [horbit, ← hB]; exact hv
      rw [← hj]
      have he := hpowOrbit j (hBsub hu) (hBsub hv) hvu
      have htarget : (σ ^ j) u = t • u := congrArg (fun s : Perm X => s u) hj
      rwa [htarget, htorbit, ← hB] at he
    exact mem_stabilizer_iff.mp hStab
  have hcop : Nat.Coprime (orderOf g) k := by
    rw [hgord, hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hkpos hkp
  have hσord : orderOf σ = p := hcop.orderOf_pow.trans hgord
  let t : C := ⟨σ, Subgroup.mem_zpowers σ⟩
  have htord : orderOf t = p := (Subgroup.orderOf_coe t).symm.trans hσord
  have hmove : t • (B : Set X) ≠ B := by
    intro hfix
    have htfix : σ ∈ stabilizer (Perm X) (B : Set X) := mem_stabilizer_iff.mpr hfix
    have hgC : g ∈ C := mem_zpowers_pow_iff.mpr hcop.symm
    have hgfix : g ∈ stabilizer (Perm X) (B : Set X) :=
      Subgroup.zpowers_le.mpr htfix hgC
    obtain ⟨i, hi⟩ := hxy
    have hxi : x ∈ (B : Set X) := by rw [hB]; exact mem_orbit_self x
    have hyB := (mem_stabilizer_set' (B : Set X).toFinite).mp
      ((stabilizer (Perm X) (B : Set X)).zpow_mem hgfix i) hxi
    change (g ^ i) x ∈ (B : Set X) at hyB
    exact hyx (by rwa [hi, hB] at hyB)
  have hsupport := orderOf_mul_card_le_support_of_block_moved hBblock (htord.symm ▸ hp) hmove
  rw [htord] at hsupport
  have hσsupport : t.val.support.card ≤ g.support.card :=
    Finset.card_le_card (support_pow_le g k)
  have hle := Nat.le_of_mul_le_mul_left ((hsupport.trans hσsupport).trans (hmotion g hg).2) hp.pos
  exact (not_le_of_gt hqp) (hpB.trans hle)

private theorem exists_bridge_fixing_point_of_fresh_joined_component {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W : Finset X}
    (hconj : ∀ h ∈ Subgroup.closure A, ∀ a ∈ A, h * a * h⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    {g : Perm X} (hg : g ∈ A)
    (hW : ∀ x : X, x ∈ W ↔ x ∉ fixedPoints (supportGenerated A W) X)
    {x y z : X} (hx : x ∈ W) (hy : y ∈ W)
    (hyx : y ∉ orbit (supportGenerated A W) x)
    (hyK : y ∈ orbit (supportGeneratedAdjoin A W g) x)
    (hzK : z ∈ orbit (supportGeneratedAdjoin A W g) x) (hz : z ∉ W) :
    ∃ a ∈ A, a ∈ supportGeneratedAdjoin A W g ∧
      ∃ u ∈ W, ∃ v ∈ W, u ∈ orbit (supportGeneratedAdjoin A W g) x ∧
        v ∉ orbit (supportGenerated A W) u ∧ a.SameCycle u v ∧
        ∃ t ∈ orbit (supportGeneratedAdjoin A W g) x, a t = t := by
  let K := supportGeneratedAdjoin A W g
  let B : Set (Perm X) := {b | b ∈ A ∧ b.support ⊆ W}
  let B' := K.subtype ⁻¹' B
  let N := Subgroup.normalClosure B'
  have hNormal : N.Normal := by change (Subgroup.normalClosure B').Normal; infer_instance
  let C := K.subtype '' Group.conjugatesOfSet B'
  have hBA : B ⊆ A := fun _ h => h.1
  have hKA : K ≤ Subgroup.closure A :=
    Subgroup.closure_mono (Set.union_subset hBA (Set.singleton_subset_iff.mpr hg))
  have hBK : B ⊆ K := fun _ h => Subgroup.subset_closure (Or.inl h)
  have hBC : B ⊆ C := by
    intro b hb
    exact ⟨⟨b, hBK hb⟩, Group.subset_conjugatesOfSet hb, rfl⟩
  have hCK : C ⊆ K := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  have hCA : C ⊆ A := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨c, rfl⟩ := isConj_iff.mp hab
    exact hconj c.val (hKA c.property) b.val (hBA hb)
  have hNC : N.map K.subtype = Subgroup.closure C := by
    change (Subgroup.closure (Group.conjugatesOfSet B')).map K.subtype = _
    rw [MonoidHom.map_closure]
  have hNorb : orbit (Subgroup.closure C) x = orbit N x := by
    rw [← hNC]
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb, hab⟩ := Subgroup.mem_map.mp a.property
      exact mem_orbit_iff.mpr ⟨⟨b, hb⟩, congrArg (fun s : Perm X => s x) hab⟩
    · rintro ⟨a, rfl⟩
      exact mem_orbit_iff.mpr ⟨⟨a.val.val, ⟨a.val, a.property, rfl⟩⟩, rfl⟩
  have hxN : p ≤ Nat.card (orbit N x) := by
    have hpX : p ≤ Nat.card (orbit (Subgroup.closure B) x) :=
      prime_le_card_orbit_of_prime_generators hp (fun a ha => (hmotion a (hBA ha)).1) ((hW x).mp hx)
    have hsub : orbit (Subgroup.closure B) x ⊆ orbit N x := by
      rw [← hNorb]
      rintro w ⟨a, rfl⟩
      exact mem_orbit_iff.mpr ⟨⟨a.val, Subgroup.closure_mono hBC a.property⟩, rfl⟩
    exact hpX.trans (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub))
  have hNK : orbit N x = orbit K x :=
    @orbit_eq_of_normal_of_prime_generator_support X _ _ (B ∪ {g}) K rfl p hp (fun a ha => by
      have ha' : a ∈ A := (Set.union_subset hBA (Set.singleton_subset_iff.mpr hg)) ha
      refine ⟨(hmotion a ha').1, (hmotion a ha').2.trans_lt ?_⟩
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left hqp hp.pos) N hNormal x hxN
  have hstable : ∀ c ∈ Subgroup.closure C, ∀ a ∈ C, c * a * c⁻¹ ∈ C := by
    intro c hc a ha
    obtain ⟨aK, haK, rfl⟩ := ha
    let cK : K := ⟨c, (Subgroup.closure_le K).mpr hCK hc⟩
    exact ⟨cK * aK * cK⁻¹, Group.conj_mem_conjugatesOfSet haK, rfl⟩
  have hyC : y ∈ orbit (Subgroup.closure C) x := by rwa [hNorb, hNK]
  obtain ⟨a, ha, u, hu, v, hv, hvm, huv⟩ :=
    exists_prime_generator_bridges_orbits hBC hstable hp hqp
      (fun a ha => hmotion a (hCA ha)) ((hW x).mp hx) ((hW y).mp hy) hyC hyx
  have huW : u ∈ W := by
    obtain ⟨c, hc⟩ := mem_orbit_iff.mp hu
    have hw := (mem_stabilizer_set' (W : Set X).toFinite).mp
      (supportGenerated_le_stabilizer A W c.property) hx
    change c • x ∈ (W : Set X) at hw
    rwa [hc] at hw
  have huK : u ∈ orbit K x := by
    obtain ⟨a', ha'⟩ := mem_orbit_iff.mp hu
    exact mem_orbit_iff.mpr ⟨⟨a'.val, Subgroup.closure_mono Set.subset_union_left a'.property⟩, ha'⟩
  have hvu : v ∉ orbit (supportGenerated A W) u := by
    change v ∉ orbit (Subgroup.closure B) u
    rw [orbit_eq_iff.mpr hu]
    exact hv
  refine ⟨a, hCA ha, hCK ha, u, huW, v, (hW v).mpr hvm, huK, hvu, huv, ?_⟩
  obtain ⟨aK, haK, rfl⟩ := ha
  obtain ⟨b, hb, hab⟩ := Group.mem_conjugatesOfSet_iff.mp haK
  obtain ⟨c, rfl⟩ := isConj_iff.mp hab
  refine ⟨c • z, mapsTo_smul_orbit c x hzK, ?_⟩
  have hbz : b.val z = z := by
    apply notMem_support.mp
    intro h
    exact hz (hb.2 h)
  change (c.val * b.val * c.val⁻¹) (c.val z) = c.val z
  have he : c.val⁻¹ (c.val z) = z := c.val.symm_apply_apply z
  rw [mul_apply, mul_apply, he, hbz]

/-- Manning's bounded bridge lemma. If an allowed prime-order permutation
bridges two nontrivial old orbits, one such bridge adds at most `q` points. -/
theorem exists_prime_bridge_card_sdiff_le {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W : Finset X}
    (hconj : ∀ h ∈ Subgroup.closure A, ∀ a ∈ A, h * a * h⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    (hW : ∀ x : X, x ∈ W ↔ x ∉ fixedPoints (supportGenerated A W) X)
    (hex : ∃ g ∈ A, BridgesNontrivialOrbits (supportGenerated A W) g) :
    ∃ g ∈ A, BridgesNontrivialOrbits (supportGenerated A W) g ∧
      (g.support \ W).card ≤ q := by
  classical
  let H := supportGenerated A W
  let P (n : ℕ) := ∃ g ∈ A, BridgesNontrivialOrbits H g ∧ (g.support \ W).card = n
  have hP : ∃ n, P n := by
    obtain ⟨g, hg, hbridge⟩ := hex
    exact ⟨_, g, hg, hbridge, rfl⟩
  let m := Nat.find hP
  let R (n : ℕ) := ∃ g ∈ A, (g.support \ W).card = m ∧
    ∃ x ∈ W, ∃ y ∈ W, y ∉ orbit H x ∧ g.SameCycle x y ∧
      Nat.card (orbit (supportGeneratedAdjoin A W g) x) = n
  have hR : ∃ n, R n := by
    obtain ⟨g, hg, ⟨x, y, hx, hy, hyx, hxy⟩, hcard⟩ := Nat.find_spec hP
    exact ⟨_, g, hg, hcard, x, (hW x).mpr hx, y, (hW y).mpr hy, hyx, hxy, rfl⟩
  obtain ⟨g, hg, hgcard, x, hx, y, hy, hyx, hxy, hcomp⟩ := Nat.find_spec hR
  have hmin (a : Perm X) (ha : a ∈ A) (hb : BridgesNontrivialOrbits H a) :
      (g.support \ W).card ≤ (a.support \ W).card := by
    rw [hgcard]
    exact Nat.find_min' hP ⟨a, ha, hb, rfl⟩
  refine ⟨g, hg, ⟨x, y, (hW x).mp hx, (hW y).mp hy, hyx, hxy⟩, ?_⟩
  by_contra! hlarge
  let K := supportGeneratedAdjoin A W g
  let U := orbit K x
  have hyK : y ∈ U := mem_orbit_supportGeneratedAdjoin_of_sameCycle hxy
  have hKU : K ≤ supportGenerated A (W ∪ g.support) := by
    change Subgroup.closure ({a | a ∈ A ∧ a.support ⊆ W} ∪ {g}) ≤ _
    rw [Subgroup.closure_le]
    intro a ha
    apply Subgroup.subset_closure
    rcases ha with ha | ha
    · exact ⟨ha.1, ha.2.trans Finset.subset_union_left⟩
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨hg, Finset.subset_union_right⟩
  have hsub : U ⊆ (W : Set X) := by
    intro z hz
    by_contra hzW
    obtain ⟨a, ha, haK, u, hu, v, hv, huK, hvu, huv, t, htK, htfix⟩ :=
      exists_bridge_fixing_point_of_fresh_joined_component hconj hp hqp hmotion hg hW
        hx hy hyx hyK hz hzW
    have hab : BridgesNontrivialOrbits H a := ⟨u, v, (hW u).mp hu, (hW v).mp hv, hvu, huv⟩
    have hsupport : a.support ⊆ W ∪ g.support := by
      intro z' hz'
      by_contra hn
      exact mem_support.mp hz' ((mem_fixingSubgroup_iff _).mp
        (supportGenerated_le_fixingSubgroup A _ (hKU haK)) z' hn)
    have hnewSub : a.support \ W ⊆ g.support \ W := by
      intro z' hz'
      obtain ⟨hz'S, hz'W⟩ := Finset.mem_sdiff.mp hz'
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (hsupport hz'S)).resolve_left hz'W, hz'W⟩
    have hnew : a.support \ W = g.support \ W :=
      Finset.eq_of_subset_of_card_le hnewSub (hmin a ha hab)
    have htW : t ∈ W := by
      by_contra hnot
      obtain ⟨k, hk⟩ := mem_orbit_iff.mp htK
      have htUnion := (mem_stabilizer_set' ((W ∪ g.support : Finset X) : Set X).toFinite).mp
        (supportGenerated_le_stabilizer A _ (hKU k.property)) (Finset.mem_union_left _ hx)
      change k • x ∈ (↑(W ∪ g.support) : Set X) at htUnion
      rw [hk] at htUnion
      have htnew : t ∈ g.support \ W :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp htUnion).resolve_left hnot, hnot⟩
      exact mem_support.mp (Finset.mem_sdiff.mp (hnew.symm ▸ htnew)).1 htfix
    let K' := supportGeneratedAdjoin A W a
    have hK' : K' ≤ K := by
      change Subgroup.closure ({b | b ∈ A ∧ b.support ⊆ W} ∪ {a}) ≤ K
      exact (Subgroup.closure_le K).mpr
        (Set.union_subset (fun _ hb => Subgroup.subset_closure (Or.inl hb))
          (Set.singleton_subset_iff.mpr haK))
    have htN : t ∉ orbit K' u := by
      intro ht
      have hOrbit : orbit K' t = orbit K' u := orbit_eq_iff.mpr ht
      have hu' : u ∈ orbit K' t := by rw [hOrbit]; exact mem_orbit_self u
      have hv' : v ∈ orbit K' t := by
        rw [hOrbit]
        exact mem_orbit_supportGeneratedAdjoin_of_sameCycle huv
      have hlarge' : q < (a.support \ W).card := by rwa [hnew]
      have hmin' (b : Perm X) (hb : b ∈ A) (hbb : BridgesNontrivialOrbits H b) :
          (a.support \ W).card ≤ (b.support \ W).card := by
        rw [hnew]
        exact hmin b hb hbb
      exact mem_support.mp (mem_support_of_old_mem_joined_component_of_large_minimal_bridge
        hconj hp hp₂ hqp hmotion ha hlarge' hmin' hW hu hv hvu htW hu' hv') htfix
    have hUsub : orbit K' u ⊆ U := by
      rintro w ⟨k, rfl⟩
      exact mapsTo_smul_orbit (⟨k.val, hK' k.property⟩ : K) x huK
    have hUlt : Nat.card (orbit K' u) < Nat.card U := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard
        (Set.ssubset_iff_subset_ne.mpr ⟨hUsub, fun he => htN (he.symm ▸ htK)⟩) U.toFinite
    have hleast : Nat.find hR ≤ Nat.card (orbit K' u) := Nat.find_min' hR
      ⟨a, ha, by rw [hnew, hgcard], u, hu, v, hv, hvu, huv, rfl⟩
    rw [← hcomp] at hleast
    exact (not_lt_of_ge hleast) hUlt
  exact (not_le_of_gt hlarge) (not_large_minimal_bridge_of_joined_component_subset
    hconj hp hqp hmotion hg hmin hW hx hyx hxy hsub)

end Erdos1163

/-- info: 'Erdos1163.exists_prime_bridge_card_sdiff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_prime_bridge_card_sdiff_le

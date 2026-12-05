module

public import Erdos1163.ManningPrimeOrbit
import Erdos1163.ManningCyclicBoundary

/-!
# Support comparisons for orbit merging

Manning's bounded orbit-merging argument compares a prime-order bridge
with the subgroup generated on a smaller union of supports.
-/

@[expose] public section

namespace Erdos1163

open Equiv Equiv.Perm MulAction
open scoped Pointwise

/-- A permutation bridges nontrivial orbits if one of its cycles contains
points from two different nontrivial orbits of the subgroup. -/
def BridgesNontrivialOrbits {X : Type*} (H : Subgroup (Perm X)) (g : Perm X) : Prop :=
  ∃ x y : X, x ∉ fixedPoints H X ∧ y ∉ fixedPoints H X ∧
    y ∉ orbit H x ∧ g.SameCycle x y

private theorem not_fixedPoints_of_mem_orbit {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (hx : x ∉ fixedPoints G X) (hy : y ∈ orbit G x) :
    y ∉ fixedPoints G X := by
  intro h
  have hxy : x ∈ orbit G y := by rw [orbit_eq_iff.mpr hy]; exact mem_orbit_self x
  have he := mem_fixedPoints'.mp h x hxy
  rw [← he] at h
  exact hx h

/-- The moved points of a supported subgroup are its entire allowed support
when every point there is moved by a supported generator. -/
theorem mem_support_iff_not_fixedPoints_of_supportGenerated {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W : Finset X}
    (hcover : ∀ x ∈ W, ∃ a ∈ A, a.support ⊆ W ∧ x ∈ a.support) (x : X) :
    x ∈ W ↔ x ∉ fixedPoints (supportGenerated A W) X := by
  refine ⟨fun hx hfix => ?_, fun hmov => ?_⟩
  · obtain ⟨a, ha, hW, hxA⟩ := hcover x hx
    exact mem_support.mp hxA (mem_fixedPoints.mp hfix
      ⟨a, Subgroup.subset_closure ⟨ha, hW⟩⟩)
  · by_contra hx
    exact hmov (mem_fixedPoints.mpr fun a =>
      (mem_fixingSubgroup_iff _).mp (supportGenerated_le_fixingSubgroup A W a.property) x hx)

/-- Below the least number of new points used by a bridge, a supported
enlargement cannot merge any nontrivial old orbits. -/
theorem mem_old_orbit_of_mem_small_extension_orbit {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W T : Finset X}
    (hWT : W ⊆ T)
    (hconj : ∀ g ∈ Subgroup.closure A, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    {p q m : ℕ} (hp : p.Prime) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    (hmin : ∀ a ∈ A, BridgesNontrivialOrbits (supportGenerated A W) a →
      m ≤ (a.support \ W).card) (hsmall : (T \ W).card < m)
    {x y : X} (hx : x ∉ fixedPoints (supportGenerated A W) X)
    (hy : y ∉ fixedPoints (supportGenerated A W) X)
    (hyT : y ∈ orbit (supportGenerated A T) x) :
    y ∈ orbit (supportGenerated A W) x := by
  by_contra hyW
  let A' : Set (Perm X) := {a | a ∈ A ∧ a.support ⊆ T}
  let B' : Set (Perm X) := {a | a ∈ A ∧ a.support ⊆ W}
  have hBA : B' ⊆ A' := fun _ ha => ⟨ha.1, ha.2.trans hWT⟩
  have hstable : ∀ g ∈ Subgroup.closure A', ∀ a ∈ A', g * a * g⁻¹ ∈ A' := by
    intro g hg a ha
    have hgA : g ∈ Subgroup.closure A := Subgroup.closure_mono (fun _ ha' => ha'.1) hg
    refine ⟨hconj g hgA a ha.1, ?_⟩
    have hgT : g ∈ stabilizer (Perm X) (T : Set X) :=
      supportGenerated_le_stabilizer A T hg
    rw [support_conj]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    exact (mem_stabilizer_set' (T : Set X).toFinite).mp hgT (ha.2 hw)
  obtain ⟨a, ha, u, hu, v, hv, hvm, huv⟩ := exists_prime_generator_bridges_orbits
    hBA hstable hp hqp (fun a ha => hmotion a ha.1) hx hy hyT hyW
  have hb : BridgesNontrivialOrbits (supportGenerated A W) a := by
    refine ⟨u, v, not_fixedPoints_of_mem_orbit hx hu, hvm, ?_, huv⟩
    change v ∉ orbit (Subgroup.closure B') u
    rw [orbit_eq_iff.mpr hu]
    exact hv
  exact (not_le_of_gt hsmall) ((hmin a ha.1 hb).trans
    (Finset.card_le_card (Finset.sdiff_subset_sdiff_left W ha.2)))

/-- A power taking a new point to a new point cannot mix nontrivial old
orbits when the original permutation is a minimum-new-point bridge. -/
theorem mem_old_orbit_of_mem_translated_orbit_of_minimal_bridge {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W : Finset X}
    (hconj : ∀ h ∈ Subgroup.closure A, ∀ a ∈ A, h * a * h⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    {g : Perm X} (hg : g ∈ A)
    (hmin : ∀ a ∈ A, BridgesNontrivialOrbits (supportGenerated A W) a →
      (g.support \ W).card ≤ (a.support \ W).card) {k : ℕ} {u : X}
    (hu : u ∈ g.support \ W) (hgu : (g ^ k) u ∈ g.support \ W)
    {x y z : X}
    (hxm : x ∉ fixedPoints (supportGenerated A W) X)
    (hym : y ∉ fixedPoints (supportGenerated A W) X)
    (hxz : (g ^ k)⁻¹ x ∈ orbit (supportGenerated A W) z)
    (hyz : (g ^ k)⁻¹ y ∈ orbit (supportGenerated A W) z) :
    y ∈ orbit (supportGenerated A W) x := by
  let σ := g ^ k
  let T := W ∪ W.map σ.toEmbedding
  have hW : W ⊆ T := Finset.subset_union_left
  have hmap : W.map σ.toEmbedding ⊆ T := Finset.subset_union_right
  have hTs : T \ W ⊆ g.support \ W := by
    intro a ha
    obtain ⟨haT, haW⟩ := Finset.mem_sdiff.mp ha
    have haM := (Finset.mem_union.mp haT).resolve_left haW
    obtain ⟨b, hbW, rfl⟩ := Finset.mem_map.mp haM
    have hb : b ∈ g.support := by
      apply mem_support.mpr
      intro hfix
      apply haW
      change (g ^ k) b ∈ W
      rwa [pow_apply_eq_self_of_apply_eq_self hfix k]
    exact Finset.mem_sdiff.mpr ⟨pow_apply_mem_support.mpr hb, haW⟩
  have hsmall : (T \ W).card < (g.support \ W).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hTs, fun he => ?_⟩
    obtain ⟨huT, huW⟩ := Finset.mem_sdiff.mp (he.symm ▸ hgu)
    obtain ⟨w, hw, hwEq⟩ := Finset.mem_map.mp ((Finset.mem_union.mp huT).resolve_left huW)
    have heq : w = u := σ.injective hwEq
    exact (Finset.mem_sdiff.mp hu).2 (heq ▸ hw)
  have hyx : σ⁻¹ y ∈ orbit (supportGenerated A W) (σ⁻¹ x) := by
    rw [orbit_eq_iff.mpr hxz]
    exact hyz
  obtain ⟨a, ha⟩ := mem_orbit_iff.mp hyx
  have hσ : σ ∈ Subgroup.closure A :=
    (Subgroup.closure A).pow_mem (Subgroup.subset_closure hg) k
  have hconjT : σ * a.val * σ⁻¹ ∈ supportGenerated A T :=
    supportGenerated_mono A hmap (supportGenerated_conj_le σ W (hconj σ hσ)
      ⟨a.val, a.property, rfl⟩)
  have hyt : y ∈ orbit (supportGenerated A T) x := by
    refine mem_orbit_iff.mpr ⟨⟨_, hconjT⟩, ?_⟩
    change (σ * a.val * σ⁻¹) x = y
    change a.val (σ⁻¹ x) = σ⁻¹ y at ha
    rw [mul_apply, mul_apply, ha]
    exact σ.apply_symm_apply y
  exact mem_old_orbit_of_mem_small_extension_orbit hW hconj hp hqp hmotion hmin hsmall
    hxm hym hyt

private theorem pow_zmod_val_apply_add {X : Type*} {g : Perm X} {p : ℕ} [NeZero p]
    (hg : orderOf g = p) (x : X) (s t : ZMod p) :
    (g ^ (s + t).val) x = (g ^ t.val) ((g ^ s.val) x) := by
  have he : g ^ ((s.val + t.val) % p) = g ^ (s.val + t.val) := by
    simpa only [hg] using pow_mod_orderOf g (s.val + t.val)
  rw [ZMod.val_add, he, Nat.add_comm, pow_add, mul_apply]

/-- An old orbit joined by a minimum bridge using more than `q` new
points must have a disjoint translate by a power of the bridge. -/
theorem exists_disjoint_pow_orbit_of_large_minimal_bridge {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W : Finset X}
    (hconj : ∀ h ∈ Subgroup.closure A, ∀ a ∈ A, h * a * h⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    {g : Perm X} (hg : g ∈ A) (hlarge : q < (g.support \ W).card)
    (hmin : ∀ a ∈ A, BridgesNontrivialOrbits (supportGenerated A W) a →
      (g.support \ W).card ≤ (a.support \ W).card)
    (hW : ∀ x : X, x ∈ W ↔ x ∉ fixedPoints (supportGenerated A W) X)
    {x y : X} (hx : x ∈ W) (hy : y ∈ W)
    (hyx : y ∉ orbit (supportGenerated A W) x) (hxy : g.SameCycle x y) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧
      ∀ a ∈ orbit (supportGenerated A W) x, (g ^ k) a ∉ orbit (supportGenerated A W) x := by
  classical
  by_contra! hnone
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let H := supportGenerated A W
  let E := g.support \ W
  let f (k : ZMod p) : X := (g ^ k.val) x
  let S : Finset (ZMod p) := Finset.univ.filter fun k => f k ∈ orbit H x
  let F : Finset (ZMod p) := Finset.univ.filter fun k => f k ∉ W
  let D : Set (ZMod p) := {k | ∃ a ∈ E, (g ^ k.val) a ∈ E}
  have horder := (hmotion g hg).1
  have hfadd (u v : ZMod p) : f (u + v) = (g ^ v.val) (f u) :=
    pow_zmod_val_apply_add horder x u v
  have hS (k : ZMod p) : k ∈ S ↔ f k ∈ orbit H x := by simp [S]
  have hF (k : ZMod p) : k ∈ F ↔ f k ∉ W := by simp [F]
  have horbitW (a : X) (ha : a ∈ orbit H x) : a ∈ W :=
    (hW a).mpr (not_fixedPoints_of_mem_orbit ((hW x).mp hx) ha)
  have hxSupp : x ∈ g.support := by
    apply mem_support.mpr
    intro hfix
    exact hyx (hxy.eq_of_left hfix ▸ mem_orbit_self x)
  have hfSupp (k : ZMod p) : f k ∈ g.support := pow_apply_mem_support.mpr hxSupp
  have hSnon : S.Nonempty := ⟨0, (hS 0).mpr (by simp [f])⟩
  have hdisj : Disjoint S F := Finset.disjoint_left.mpr fun a ha hfa =>
    (hF a).mp hfa (horbitW (f a) ((hS a).mp ha))
  have hproper : ∃ k : ZMod p, k ∉ S ∪ F := by
    obtain ⟨k, hkp, hky⟩ := hxy.exists_pow_eq'
    rw [horder] at hkp
    have hfy : f (k : ZMod p) = y := by
      change (g ^ (k : ZMod p).val) x = y
      rwa [ZMod.val_natCast_of_lt hkp]
    refine ⟨k, ?_⟩
    rw [Finset.mem_union, hS, hF, hfy]
    exact fun h => h.elim hyx (fun hin => hin hy)
  have hneg : ∀ k ∈ D, -k ∈ D := by
    rintro k ⟨a, ha, hka⟩
    refine ⟨(g ^ k.val) a, hka, ?_⟩
    have he := pow_zmod_val_apply_add horder a k (-k)
    simp only [add_neg_cancel, ZMod.val_zero, pow_zero, one_apply] at he
    rwa [← he]
  have hdiff : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → a - b ∈ D := by
    intro a ha b hb _
    refine ⟨f b, Finset.mem_sdiff.mpr ⟨hfSupp b, (hF b).mp hb⟩, ?_⟩
    have he := hfadd b (a - b)
    rw [add_comm b, sub_add_cancel] at he
    rw [← he]
    exact Finset.mem_sdiff.mpr ⟨hfSupp a, (hF a).mp ha⟩
  have hmove : ∀ a ∈ S, ∀ k ∈ D, a + k ∈ S ∪ F := by
    intro a ha k hk
    by_cases hk0 : k = 0
    · rw [hk0, add_zero]
      exact Finset.mem_union_left _ ha
    by_cases hfa : f (a + k) ∈ W
    · have hkpos : 0 < k.val := ZMod.val_pos.mpr hk0
      obtain ⟨b, hb, hkb⟩ := hnone k.val hkpos (ZMod.val_lt k)
      obtain ⟨u, hu, hku⟩ := hk
      have hkbW := horbitW ((g ^ k.val) b) hkb
      have hbx : (g ^ k.val)⁻¹ ((g ^ k.val) b) ∈ orbit H x := by
        rw [show (g ^ k.val)⁻¹ ((g ^ k.val) b) = b from (g ^ k.val).symm_apply_apply b]
        exact hb
      have hax : (g ^ k.val)⁻¹ (f (a + k)) ∈ orbit H x := by
        rw [hfadd, show (g ^ k.val)⁻¹ ((g ^ k.val) (f a)) = f a from
          (g ^ k.val).symm_apply_apply (f a)]
        exact (hS a).mp ha
      have he := mem_old_orbit_of_mem_translated_orbit_of_minimal_bridge hconj hp hqp
        hmotion hg hmin hu hku ((hW _).mp hkbW) ((hW _).mp hfa) hbx hax
      rw [orbit_eq_iff.mpr hkb] at he
      exact Finset.mem_union_left _ ((hS _).mpr he)
    · exact Finset.mem_union_right _ ((hF _).mpr hfa)
  obtain ⟨a, ha, b, hb, hab, habCycle⟩ := exists_distinct_sameCycle_of_card_gt hp horder
    (hmotion g hg).2 (show E ⊆ g.support from Finset.sdiff_subset) hlarge
  obtain ⟨k, hkp, hkab⟩ := habCycle.exists_pow_eq'
  rw [horder] at hkp
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => hab (by simpa [h] using hkab)
  have hkD : (k : ZMod p) ∈ D := by
    refine ⟨a, ha, ?_⟩
    rw [ZMod.val_natCast_of_lt hkp, hkab]
    exact hb
  have he := manning_cyclic_boundary hp hp₂ hSnon hdisj hproper hneg hdiff hmove _ hkD
  have hzero : k = 0 := by
    have he' := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt hkp, ZMod.val_zero] at he'
  exact hkpos.ne' hzero

/-- The supported generators on an old set, with one additional permutation. -/
def supportGeneratedAdjoin {X : Type*} [Fintype X] [DecidableEq X]
    (A : Set (Perm X)) (W : Finset X) (g : Perm X) : Subgroup (Perm X) :=
  Subgroup.closure ({a | a ∈ A ∧ a.support ⊆ W} ∪ {g})

theorem mem_orbit_supportGeneratedAdjoin_of_sameCycle {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W : Finset X} {g : Perm X} {x y : X}
    (hxy : g.SameCycle x y) : y ∈ orbit (supportGeneratedAdjoin A W g) x := by
  obtain ⟨j, hj⟩ := hxy
  let K := supportGeneratedAdjoin A W g
  have hg : g ∈ K := Subgroup.subset_closure (Or.inr (Set.mem_singleton _))
  exact mem_orbit_iff.mpr ⟨⟨g ^ j, K.zpow_mem hg j⟩, hj⟩

/-- In a joined component of a minimum bridge using more than `q` new
points, the bridge moves every old point. -/
theorem mem_support_of_old_mem_joined_component_of_large_minimal_bridge {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {W : Finset X}
    (hconj : ∀ h ∈ Subgroup.closure A, ∀ a ∈ A, h * a * h⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    {g : Perm X} (hg : g ∈ A) (hlarge : q < (g.support \ W).card)
    (hmin : ∀ a ∈ A, BridgesNontrivialOrbits (supportGenerated A W) a →
      (g.support \ W).card ≤ (a.support \ W).card)
    (hW : ∀ x : X, x ∈ W ↔ x ∉ fixedPoints (supportGenerated A W) X)
    {x y z : X} (hx : x ∈ W) (hy : y ∈ W) (hyx : y ∉ orbit (supportGenerated A W) x)
    (hz : z ∈ W) (hxz : x ∈ orbit (supportGeneratedAdjoin A W g) z)
    (hyz : y ∈ orbit (supportGeneratedAdjoin A W g) z) :
    z ∈ g.support := by
  classical
  let H := supportGenerated A W
  let K := supportGeneratedAdjoin A W g
  let B : Set (Perm X) := {a | a ∈ A ∧ a.support ⊆ W}
  let S := (orbit H z).toFinite.toFinset
  have hS : (S : Set X) = orbit H z := Set.Finite.coe_toFinset _
  have he : ∃ u ∈ orbit H z, ∃ v ∈ W, v ∉ orbit H z ∧ g.SameCycle u v := by
    by_contra! hnone
    have hfix (u : X) (hu : u ∈ outsideCyclePoints g S) : u ∈ fixedPoints H X := by
      obtain ⟨huS, v, hvS, huv⟩ := mem_outsideCyclePoints_iff.mp hu
      have hv : v ∈ orbit H z := hS ▸ hvS
      have hu' : u ∉ orbit H z := hS ▸ huS
      by_contra huN
      exact hnone v hv u ((hW u).mpr huN) hu' huv.symm
    have hK : orbit K z = (↑(S ∪ outsideCyclePoints g S) : Set X) :=
      orbit_closure_union_singleton_eq_of_no_bridge (B := B) hS.symm hfix
    have hmove (u : X) (hu : u ∈ W) (huK : u ∈ orbit K z) : u ∈ orbit H z := by
      rw [hK] at huK
      rcases Finset.mem_union.mp huK with huS | huF
      · exact hS ▸ huS
      · exact ((hW u).mp hu (hfix u huF)).elim
    have hxH := hmove x hx hxz
    have hyH := hmove y hy hyz
    apply hyx
    change y ∈ orbit H x
    rw [orbit_eq_iff.mpr hxH]
    exact hyH
  obtain ⟨u, hu, v, hv, hvz, huv⟩ := he
  have huW : u ∈ W := (hW u).mpr (not_fixedPoints_of_mem_orbit ((hW z).mp hz) hu)
  have hOrbit : orbit H u = orbit H z := orbit_eq_iff.mpr hu
  have hvu : v ∉ orbit H u := hOrbit.symm ▸ hvz
  obtain ⟨k, _, _, hk⟩ := exists_disjoint_pow_orbit_of_large_minimal_bridge hconj hp hp₂ hqp
    hmotion hg hlarge hmin hW huW hv hvu huv
  apply mem_support.mpr
  intro hfix
  have hzH : z ∈ orbit H u := by rw [hOrbit]; exact mem_orbit_self z
  exact hk z hzH (by rwa [pow_apply_eq_self_of_apply_eq_self hfix k])

end Erdos1163

/-- info: 'Erdos1163.mem_old_orbit_of_mem_small_extension_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.mem_old_orbit_of_mem_small_extension_orbit

/-- info: 'Erdos1163.mem_old_orbit_of_mem_translated_orbit_of_minimal_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.mem_old_orbit_of_mem_translated_orbit_of_minimal_bridge

/-- info: 'Erdos1163.exists_disjoint_pow_orbit_of_large_minimal_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_disjoint_pow_orbit_of_large_minimal_bridge

/-- info: 'Erdos1163.mem_support_of_old_mem_joined_component_of_large_minimal_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.mem_support_of_old_mem_joined_component_of_large_minimal_bridge

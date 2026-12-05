module

public import Erdos1163.ManningBoundedMerge

/-!
# Terminal supports for prime-order elements

Let a conjugation-closed family generating a transitive group consist of order-`p` permutations
moving at most `p*q` points, with `p > 2` prime and `q < p`. If `S` is a proper union of their
supports with `|S| ≥ max p (p*q)`, it extends to a larger union of supports adding at most `q`
points (`exists_small_extension_of_prime_support`). In a primitive group, an order-`p` element `g`
with proper support of size `p*q` and `0 < q < p` belongs to a subgroup fixing exactly one point,
whose nonsingleton orbits all meet that support (`exists_terminal_support_of_prime_order`).
-/

@[expose] public section

open Equiv Equiv.Perm MulAction Subgroup
open scoped Classical Pointwise

namespace Erdos1163

/-- A proper supported set can be enlarged by at most `q` points. If its
supported group has several orbits, a bounded bridge joins two of them. -/
theorem exists_small_extension_of_prime_support {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {S : Finset X}
    (htrans : IsPretransitive (Subgroup.closure A) X)
    (hconj : ∀ c ∈ Subgroup.closure A, ∀ a ∈ A, c * a * c⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (hqp : q < p)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    (hsize : p * q ≤ S.card) (hlarge : p ≤ S.card) (hproper : S ≠ Finset.univ)
    (hS : ∀ x ∈ S, ∃ a ∈ A, a.support ⊆ S ∧ x ∈ a.support) :
    ∃ T : Finset X, S ⊂ T ∧ (T \ S).card ≤ q ∧
      ∀ x ∈ T, ∃ a ∈ A, a.support ⊆ T ∧ x ∈ a.support := by
  let H := supportGenerated A S
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (hp.pos.trans_le hlarge)
  have horbit (z : X) (hz : z ∈ S) : orbit H z ⊆ (S : Set X) := by
    rintro _ ⟨c, rfl⟩
    exact (mem_stabilizer_set' (S : Set X).toFinite).mp
      (supportGenerated_le_stabilizer A S c.property) hz
  by_cases h : orbit H x = (S : Set X)
  · have hproper' : (S : Set X) ≠ Set.univ := fun he =>
      hproper (Finset.coe_inj.mp (he.trans Finset.coe_univ.symm))
    obtain ⟨a, ha, y, hy, hay⟩ := exists_generator_moves_outside htrans ⟨x, hx⟩ hproper'
    obtain ⟨T, hST, hTorbit, hcard⟩ := exists_transitive_support_extension hconj h hp hqp
      hlarge hmotion ⟨a, ha, (hmotion a ha).2.trans hsize, y, hy, hay⟩
    refine ⟨T, hST, hcard, fun z hz => ?_⟩
    obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne
      (Nat.lt_of_lt_of_le hp.one_lt (hlarge.trans (Finset.card_le_card hST.le))) z
    have hz' : z ∈ orbit (supportGenerated A T) x := hTorbit.symm ▸ hz
    have hw' : w ∈ orbit (supportGenerated A T) z := by
      rw [orbit_eq_iff.mpr hz', hTorbit]
      exact hw
    obtain ⟨b, hb, v, hv, hbv⟩ := exists_generator_moves_outside_of_mem_orbit
      (S := {z}) (Set.mem_singleton z) (Set.mem_singleton_iff.not.mpr hwz) hw'
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact ⟨b, hb.1, hb.2, mem_support.mpr (Set.mem_singleton_iff.not.mp hbv)⟩
  · obtain ⟨y, hyS, hy⟩ : ∃ y ∈ S, y ∉ orbit H x := by
      by_contra! hno
      exact h (Set.Subset.antisymm (horbit x hx) fun y hy => hno y hy)
    let B := {a : Perm X | a ∈ A ∧ a.support ⊆ S}
    have hfixed := mem_support_iff_not_fixedPoints_of_supportGenerated hS
    let _ : IsPretransitive (Subgroup.closure A) X := htrans
    have hyA : y ∈ orbit (Subgroup.closure A) x :=
      mem_orbit_iff.mpr (exists_smul_eq (Subgroup.closure A) x y)
    obtain ⟨a, ha, v, hv, w, hw, hwm, hc⟩ :=
      exists_prime_generator_bridges_orbits (B := B) (fun _ ha => ha.1) hconj hp hqp hmotion
        ((hfixed x).mp hx) ((hfixed y).mp hyS) hyA hy
    change v ∈ orbit H x at hv
    change w ∉ orbit H x at hw
    have hvm : v ∉ fixedPoints H X := by
      intro hvfix
      have hxv : x ∈ orbit H v := by
        rw [orbit_eq_iff.mpr hv]
        exact mem_orbit_self x
      apply (hfixed x).mp hx
      rwa [mem_fixedPoints'.mp hvfix x hxv]
    have hbridge : BridgesNontrivialOrbits H a :=
      ⟨v, w, hvm, hwm, fun hh => hw (orbit_eq_iff.mpr hv ▸ hh), hc⟩
    obtain ⟨b, hb, ⟨v, w, _, _, hbw, k, hk⟩, hcard⟩ :=
      exists_prime_bridge_card_sdiff_le hconj hp hp₂ hqp hmotion hfixed ⟨a, ha, hbridge⟩
    let T := S ∪ b.support
    have hST : S ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun he => ?_⟩
      have hbS : b.support ⊆ S := he.symm ▸ Finset.subset_union_right
      let z : H := ⟨b, Subgroup.subset_closure ⟨hb, hbS⟩⟩
      exact hbw (mem_orbit_iff.mpr ⟨z ^ k, hk⟩)
    have he : T \ S = b.support \ S := by
      ext z
      by_cases hz : z ∈ S <;> simp [T, hz]
    refine ⟨T, hST, he.symm ▸ hcard, fun z hz => ?_⟩
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨c, hc, hcS, hcz⟩ := hS z hz
      exact ⟨c, hc, hcS.trans hST.le, hcz⟩
    · exact ⟨b, hb, Finset.subset_union_right, hz⟩

/-- info: 'Erdos1163.exists_small_extension_of_prime_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_extension_of_prime_support

private theorem orbit_meets_seed_of_small_extension {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {seed S T : Finset X}
    {p : ℕ} (hp : p.Prime) (horder : ∀ a ∈ A, orderOf a = p)
    (hST : S ⊆ T) (hsmall : (T \ S).card < p)
    (hT : ∀ x ∈ T, ∃ a ∈ A, a.support ⊆ T ∧ x ∈ a.support)
    (hS : ∀ x ∈ S, ∃ y ∈ seed, y ∈ orbit (supportGenerated A S) x) :
    ∀ x ∈ T, ∃ y ∈ seed, y ∈ orbit (supportGenerated A T) x := by
  intro x hx
  let H := supportGenerated A T
  have horbit : orbit H x ⊆ (T : Set X) := by
    rintro _ ⟨g, rfl⟩
    exact (mem_stabilizer_set' (T : Set X).toFinite).mp
      (supportGenerated_le_stabilizer A T g.property) hx
  obtain ⟨a, ha, haT, hax⟩ := hT x hx
  let b : H := ⟨a, Subgroup.subset_closure ⟨ha, haT⟩⟩
  have hnot : x ∉ fixedPoints H X := fun h => (mem_support.mp hax) (h b)
  have hcard : p ≤ Nat.card (orbit H x) :=
    prime_le_card_orbit_of_prime_generators hp (fun a h => horder a h.1) hnot
  have he : ∃ z ∈ S, z ∈ orbit H x := by
    by_contra! h
    have hsub : orbit H x ⊆ (↑(T \ S) : Set X) := fun z hz =>
      Finset.mem_sdiff.mpr ⟨horbit hz, fun hzS => h z hzS hz⟩
    have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have hTcard : Nat.card (↑(T \ S) : Set X) = (T \ S).card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hTcard] at hle
    exact hsmall.not_ge (hcard.trans hle)
  obtain ⟨z, hz, hxz⟩ := he
  obtain ⟨y, hy, c, hcy⟩ := hS z hz
  refine ⟨y, hy, ?_⟩
  change y ∈ orbit H x
  rw [← orbit_eq_iff.mpr hxz]
  exact ⟨⟨c.val, supportGenerated_mono A hST c.property⟩, hcy⟩

/-- If every proper support covered by allowed generators admits a small
enlargement, there is a support missing one point whose orbits all meet the
support of the original generator. -/
theorem exists_support_compl_singleton_of_small_extensions {X : Type*}
    [Fintype X] [DecidableEq X] {G : Subgroup (Perm X)} (hG : IsPreprimitive G X)
    {A : Set (Perm X)} (hconj : ∀ c ∈ G, ∀ a ∈ A, c * a * c⁻¹ ∈ A)
    {p q : ℕ} (hp : p.Prime) (hqp : q < p) (horder : ∀ a ∈ A, orderOf a = p)
    {g : Perm X} (hg : g ∈ A) (hproper : g.support ≠ Finset.univ)
    (hext : ∀ S : Finset X, g.support ⊆ S → S ≠ Finset.univ →
      (∀ x ∈ S, ∃ a ∈ A, a.support ⊆ S ∧ x ∈ a.support) →
      ∃ T : Finset X, S ⊂ T ∧ (T \ S).card ≤ q ∧
        (∀ x ∈ T, ∃ a ∈ A, a.support ⊆ T ∧ x ∈ a.support)) :
    ∃ (S : Finset X) (a : X), g.support ⊆ S ∧ Sᶜ = {a} ∧
      (∀ x ∈ S, ∃ b ∈ A, b.support ⊆ S ∧ x ∈ b.support) ∧
      (∀ x ∈ S, ∃ y ∈ g.support, y ∈ orbit (supportGenerated A S) x) := by
  let P (S : Finset X) := g.support ⊆ S ∧ S ≠ Finset.univ ∧
    (∀ x ∈ S, ∃ b ∈ A, b.support ⊆ S ∧ x ∈ b.support) ∧
    (∀ x ∈ S, ∃ y ∈ g.support, y ∈ orbit (supportGenerated A S) x)
  have hseed : P g.support :=
    ⟨fun _ h => h, hproper, fun x hx => ⟨g, hg, fun _ h => h, hx⟩,
      fun x hx => ⟨x, hx, mem_orbit_self x⟩⟩
  let candidates := Finset.univ.filter P
  have hmem {S : Finset X} : S ∈ candidates ↔ P S := by simp [candidates]
  obtain ⟨S, hS, hmax⟩ := candidates.exists_max_image Finset.card ⟨_, hmem.mpr hseed⟩
  obtain ⟨hseedS, hproperS, hcoverS, hmeetS⟩ := hmem.mp hS
  have hfull {T : Finset X} (hST : S ⊂ T) (hsmall : (T \ S).card < p)
      (hT : ∀ x ∈ T, ∃ b ∈ A, b.support ⊆ T ∧ x ∈ b.support) : T = Finset.univ := by
    by_contra hne
    have hPT : P T := ⟨hseedS.trans hST.le, hne, hT,
      orbit_meets_seed_of_small_extension hp horder hST.le hsmall hT hmeetS⟩
    exact (not_le_of_gt (Finset.card_lt_card hST)) (hmax T (hmem.mpr hPT))
  obtain ⟨T, hST, hq, hcoverT⟩ := hext S hseedS hproperS hcoverS
  obtain rfl := hfull hST (hq.trans_lt hqp) hcoverT
  have hmin : ∀ b ∈ A, (b.support \ S).Nonempty →
      (Finset.univ \ S).card ≤ (b.support \ S).card := by
    intro b hb hbS
    by_contra! hlt
    let U := S ∪ b.support
    have hSU : S ⊂ U := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
      intro he
      obtain ⟨x, hx⟩ := hbS
      have hxU : x ∈ U := Finset.mem_union_right S (Finset.mem_sdiff.mp hx).1
      exact (Finset.mem_sdiff.mp hx).2 (he ▸ hxU)
    have he : U \ S = b.support \ S := by
      ext x
      by_cases hx : x ∈ S <;> simp [U, hx]
    have hU : ∀ x ∈ U, ∃ c ∈ A, c.support ⊆ U ∧ x ∈ c.support := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨c, hc, hcS, hcx⟩ := hcoverS x hx
        exact ⟨c, hc, hcS.trans hSU.le, hcx⟩
      · exact ⟨b, hb, Finset.subset_union_right, hx⟩
    have hUfull := hfull hSU (he.symm ▸ hlt.trans (hq.trans_lt hqp)) hU
    exact hlt.ne (congrArg Finset.card (he.symm.trans (congrArg (· \ S) hUfull)))
  have hblock : IsBlock G (↑(Finset.univ \ S) : Set X) :=
    isBlock_fresh_support_of_minimal_extension (Finset.subset_univ S)
      (fun c => Finset.map_univ_of_surjective c.val.surjective)
      (fun c {_} hb => hconj c.val c.property _ hb) hcoverS hmin
  have hgc : 0 < g.support.card := by
    have hne : g ≠ 1 := orderOf_eq_one_iff.not.mp (by rw [horder g hg]; exact hp.ne_one)
    exact Nat.zero_lt_one.trans (Perm.one_lt_card_support_of_ne_one hne)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hgc
  have hnotuniv : (↑(Finset.univ \ S) : Set X) ≠ Set.univ := by
    intro he
    exact (Finset.mem_sdiff.mp (show x ∈ (↑(Finset.univ \ S) : Set X) by rw [he]; trivial)).2
      (hseedS hx)
  have hsub := (hG.isTrivialBlock_of_isBlock hblock).resolve_right hnotuniv
  have hle : Sᶜ.card ≤ 1 := Finset.card_le_one_iff_subsingleton.mpr <| by
    rw [Finset.compl_eq_univ_sdiff]
    exact hsub
  have hpos : 0 < Sᶜ.card := Finset.card_pos.mpr <| by
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hST)
    exact ⟨x, Finset.mem_compl.mpr hx⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show Sᶜ.card = 1 by omega)
  exact ⟨S, a, hseedS, ha, hcoverS, hmeetS⟩

/-- info: 'Erdos1163.exists_support_compl_singleton_of_small_extensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_support_compl_singleton_of_small_extensions

/-- A prime-order seed with a proper support lies in a supported group
fixing exactly one point, all of whose other orbits meet the seed. -/
theorem exists_terminal_support_of_prime_order {X : Type*}
    [Fintype X] [DecidableEq X] {G : Subgroup (Perm X)} (hG : IsPreprimitive G X)
    {p q : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (hq : 0 < q) (hqp : q < p)
    (g : G) (hg : orderOf g = p) (hsupp : g.val.support.card = p * q)
    (hproper : g.val.support ≠ Finset.univ) :
    ∃ (A : Set (Perm X)) (S : Finset X) (a : X), A ⊆ G ∧
      (∀ b ∈ A, orderOf b = p) ∧ g.val ∈ A ∧ g.val.support ⊆ S ∧ Sᶜ = {a} ∧
      (∀ x, x ∈ S ↔ x ∉ fixedPoints (supportGenerated A S) X) ∧
      (∀ x ∈ S, ∃ y ∈ g.val.support, y ∈ orbit (supportGenerated A S) x) := by
  let A := {b : Perm X | b ∈ G ∧ orderOf b = p ∧ b.support.card = p * q}
  have hA : A ⊆ G := fun _ h => h.1
  have hGcl : Subgroup.closure A ≤ G := (Subgroup.closure_le _).mpr hA
  have horder (b : Perm X) (hb : b ∈ A) : orderOf b = p := hb.2.1
  have hconj (c : Perm X) (hc : c ∈ G) (b : Perm X) (hb : b ∈ A) : c * b * c⁻¹ ∈ A := by
    have ho : orderOf (c * b * c⁻¹) = orderOf b := (MulAut.conj c).orderOf_eq b
    exact ⟨G.mul_mem (G.mul_mem hc hb.1) (G.inv_mem hc), ho.trans hb.2.1,
      by rw [support_conj, Finset.card_map, hb.2.2]⟩
  have hmem : g.val ∈ A := ⟨g.property, (Subgroup.orderOf_coe g).trans hg, hsupp⟩
  have hne : g ≠ 1 := orderOf_eq_one_iff.not.mp (by rw [hg]; exact hp.ne_one)
  have horbit (x : X) : orbit (Subgroup.closure A) x = Set.univ := by
    by_contra he
    obtain ⟨c, y, hy, hcy⟩ := exists_conjugate_moves_outside hG hne ⟨x, mem_orbit_self x⟩ he
    let z : Subgroup.closure A := ⟨c.val * g.val * c.val⁻¹,
      Subgroup.subset_closure (hconj c.val c.property g.val hmem)⟩
    obtain ⟨w, rfl⟩ := mem_orbit_iff.mp hy
    exact hcy (mem_orbit_iff.mpr ⟨z * w, mul_smul z w x⟩)
  have htrans : IsPretransitive (Subgroup.closure A) X := ⟨fun x y =>
    mem_orbit_iff.mp ((horbit x).symm ▸ Set.mem_univ y)⟩
  have hext (S : Finset X) (hS : g.val.support ⊆ S) (hproperS : S ≠ Finset.univ)
      (hcover : ∀ x ∈ S, ∃ b ∈ A, b.support ⊆ S ∧ x ∈ b.support) :
      ∃ T : Finset X, S ⊂ T ∧ (T \ S).card ≤ q ∧
        (∀ x ∈ T, ∃ b ∈ A, b.support ⊆ T ∧ x ∈ b.support) := by
    have hsize : p * q ≤ S.card := hsupp ▸ Finset.card_le_card hS
    exact exists_small_extension_of_prime_support htrans (fun c hc => hconj c (hGcl hc)) hp hp₂ hqp
      (fun b hb => ⟨hb.2.1, hb.2.2.le⟩) hsize ((Nat.le_mul_of_pos_right p hq).trans hsize)
      hproperS hcover
  obtain ⟨S, a, hS, ha, hcover, hmeet⟩ := exists_support_compl_singleton_of_small_extensions
    hG hconj hp hqp horder hmem hproper hext
  exact ⟨A, S, a, hA, horder, hmem, hS, ha, mem_support_iff_not_fixedPoints_of_supportGenerated hcover,
    hmeet⟩

/-- info: 'Erdos1163.exists_terminal_support_of_prime_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_terminal_support_of_prime_order

end Erdos1163

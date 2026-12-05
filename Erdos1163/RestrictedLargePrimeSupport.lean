module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Minimal support extensions

Suppose the generators supported on `S` act transitively on `S`, and let `T` be
a transitive extension adding as few points as possible. If the generator family
is stable under conjugation by `supportGenerated A T` and `|T \ S| < |S|`, then
`T \ S` is a block for that group
(`isBlock_fresh_support_of_minimal_transitive_extension`). This is the support
construction used in Manning's large-prime bound.
-/

@[expose] public section

namespace Erdos1163

open Equiv Equiv.Perm MulAction
open scoped Pointwise

/-- If a set meets but does not contain an orbit of the generated subgroup,
one of the generators moves a point outside the set. -/
theorem exists_generator_moves_outside_of_mem_orbit {G X : Type*} [Group G] [MulAction G X]
    [Finite X] {A : Set G} {S : Set X} {x y : X} (hx : x ∈ S) (hy : y ∉ S)
    (hxy : y ∈ orbit (Subgroup.closure A) x) :
    ∃ g ∈ A, ∃ x ∈ S, g • x ∉ S := by
  by_contra h
  have hA' : A ⊆ stabilizer G S := by
    intro g hg
    apply (mem_stabilizer_set_iff_smul_set_subset S.toFinite).mpr
    rintro _ ⟨x, hx, rfl⟩
    by_contra houtside
    exact h ⟨g, hg, x, hx, houtside⟩
  have hcl : Subgroup.closure A ≤ stabilizer G S := (Subgroup.closure_le _).mpr hA'
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp hxy
  exact hy ((mem_stabilizer_set_iff_smul_set_subset S.toFinite).mp
    (hcl g.property) ⟨x, hx, hg⟩)

/-- A generating family of a transitive action moves a point out of every
nonempty proper set. -/
theorem exists_generator_moves_outside {G X : Type*} [Group G] [MulAction G X]
    [Finite X] {A : Set G} (hA : IsPretransitive (Subgroup.closure A) X)
    {S : Set X} (hS : S.Nonempty) (hproper : S ≠ Set.univ) :
    ∃ g ∈ A, ∃ x ∈ S, g • x ∉ S := by
  let _ := hA
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hproper
  obtain ⟨g, hg⟩ := exists_smul_eq (Subgroup.closure A) x y
  exact exists_generator_moves_outside_of_mem_orbit hx hy (mem_orbit_iff.mpr ⟨g, hg⟩)

/-- In a primitive group a conjugate of any nonidentity permutation moves
a point out of each nonempty proper set. -/
theorem exists_conjugate_moves_outside {X : Type*} [Finite X]
    {G : Subgroup (Perm X)} (hG : IsPreprimitive G X) {g : G} (hg : g ≠ 1)
    {S : Set X} (hS : S.Nonempty) (hproper : S ≠ Set.univ) :
    ∃ a : G, ∃ x ∈ S, (a * g * a⁻¹) • x ∉ S := by
  let _ := hG
  let A : Set G := Group.conjugatesOfSet {g}
  let N := Subgroup.normalClosure ({g} : Set G)
  have hN : fixedPoints N X ≠ Set.univ := by
    intro h
    apply hg
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx : x ∈ fixedPoints N X := by rw [h]; exact Set.mem_univ x
    exact mem_fixedPoints.mp hx ⟨g, Subgroup.subset_normalClosure (Set.mem_singleton g)⟩
  have htrans : IsPretransitive N X :=
    IsQuasiPreprimitive.isPretransitive_of_normal hN
  obtain ⟨b, hb, x, hx, hbx⟩ :=
    exists_generator_moves_outside (A := A) htrans hS hproper
  obtain ⟨a, ha, hab⟩ := Group.mem_conjugatesOfSet_iff.mp hb
  obtain rfl := Set.mem_singleton_iff.mp ha
  obtain ⟨c, rfl⟩ := isConj_iff.mp hab
  exact ⟨c, x, hx, hbx⟩

private theorem smul_coe_finset_eq_map {X : Type*} {K : Subgroup (Perm X)}
    (g : K) (S : Finset X) :
    g • (S : Set X) = (S.map g.val.toEmbedding : Set X) := by
  rw [Finset.coe_map]
  rfl

/-- If an enlargement uses as few new points as any generator that leaves
the old support, the set of new points is a block in the enlarged action. -/
theorem isBlock_fresh_support_of_minimal_extension {X : Type*}
    [Fintype X] [DecidableEq X] {K : Subgroup (Perm X)} {A : Set (Perm X)}
    {S T : Finset X} (hST : S ⊆ T)
    (hT : ∀ g : K, T.map g.val.toEmbedding = T)
    (hconj : ∀ (g : K) {a : Perm X}, a ∈ A → g.val * a * g.val⁻¹ ∈ A)
    (hcover : ∀ x ∈ S, ∃ a ∈ A, a.support ⊆ S ∧ x ∈ a.support)
    (hmin : ∀ a ∈ A, (a.support \ S).Nonempty →
      (T \ S).card ≤ (a.support \ S).card) :
    IsBlock K (↑(T \ S) : Set X) := by
  rw [isBlock_iff_smul_eq_of_mem]
  intro g x hx hgx
  change x ∈ T \ S at hx
  change g.val x ∈ T \ S at hgx
  have hmapT : S.map g.val.toEmbedding ⊆ T := by
    rw [← hT g]
    exact Finset.map_subset_map.mpr hST
  have hsub : S.map g.val.toEmbedding \ S ⊆ T \ S :=
    Finset.sdiff_subset_sdiff_left S hmapT
  have hmiss : g.val x ∉ S.map g.val.toEmbedding := by
    intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp h
    have hyx : y = x := g.val.injective he
    exact (Finset.mem_sdiff.mp hx).2 (hyx ▸ hy)
  have hlt : (S.map g.val.toEmbedding \ S).card < (T \ S).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he =>
      hmiss (Finset.mem_sdiff.mp (he ▸ hgx)).1⟩)
  have hmapS : S.map g.val.toEmbedding ⊆ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨a, ha, has, hza⟩ := hcover z hz
    let b := g.val * a * g.val⁻¹
    have hb : b ∈ A := hconj g ha
    have hbs : b.support = a.support.map g.val.toEmbedding := support_conj
    have hz' : g.val z ∈ b.support :=
      hbs ▸ Finset.mem_map.mpr ⟨z, hza, rfl⟩
    by_contra hzS
    have hnew : (b.support \ S).Nonempty := ⟨g.val z, Finset.mem_sdiff.mpr ⟨hz', hzS⟩⟩
    have hbsub : b.support \ S ⊆ S.map g.val.toEmbedding \ S := by
      rw [hbs]
      exact Finset.sdiff_subset_sdiff_left S (Finset.map_subset_map.mpr has)
    exact (not_lt_of_ge ((hmin b hb hnew).trans (Finset.card_le_card hbsub))) hlt
  have hS : S.map g.val.toEmbedding = S :=
    Finset.eq_of_subset_of_card_le hmapS (by rw [Finset.card_map])
  rw [smul_coe_finset_eq_map, Finset.map_sdiff, hT, hS]

/-- An element of prime order that moves a block moves at least as many
points as there are in all its translates of the block. -/
theorem orderOf_mul_card_le_support_of_block_moved {X : Type*}
    [Fintype X] [DecidableEq X] {K : Subgroup (Perm X)} {B : Finset X} {g : K}
    (hB : IsBlock K (B : Set X)) (hp : (orderOf g).Prime)
    (hg : g • (B : Set X) ≠ B) :
    orderOf g * B.card ≤ g.val.support.card := by
  let C := Subgroup.zpowers g
  have hCcard : Nat.card C = orderOf g := Nat.card_zpowers g
  let _ : Fact (Nat.card C).Prime := ⟨hCcard ▸ hp⟩
  let g' : C := ⟨g, Subgroup.mem_zpowers g⟩
  let D : Set X := B
  have hstab : stabilizer C D = ⊥ := by
    rcases (stabilizer C D).eq_bot_or_eq_top_of_prime_card with h | h
    · exact h
    · exfalso
      apply hg
      have hmem : g' ∈ stabilizer C D := by rw [h]; exact Subgroup.mem_top _
      exact mem_stabilizer_iff.mp hmem
  have hblock : IsBlock C D := hB.subgroup
  have hfree {a b : C} (he : a • D = b • D) : a = b := by
    have hm : b⁻¹ * a ∈ stabilizer C D := by
      rw [mem_stabilizer_iff, mul_smul, he, inv_smul_smul]
    rw [hstab, Subgroup.mem_bot, inv_mul_eq_one] at hm
    exact hm.symm
  let f (u : C × D) : g.val.support :=
    ⟨u.1 • u.2.val, by
      rw [mem_support, ← Perm.smul_def]
      intro hf
      have he : (g' * u.1) • D = u.1 • D :=
        hblock.smul_eq_smul_of_nonempty ⟨u.1 • u.2.val,
          ⟨u.2.val, u.2.property, (mul_smul g' u.1 u.2.val).trans hf⟩,
          ⟨u.2.val, u.2.property, rfl⟩⟩
      have hone : g' = 1 := mul_right_cancel ((hfree he).trans (one_mul u.1).symm)
      exact hg (by change g' • D = D; rw [hone, one_smul])⟩
  have hf : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ he
    have he' : a • x.val = b • y.val := congrArg Subtype.val he
    have horb : a • D = b • D :=
      hblock.smul_eq_smul_of_nonempty ⟨a • x.val,
        ⟨x.val, x.property, rfl⟩, ⟨y.val, y.property, he'.symm⟩⟩
    have hab : a = b := hfree horb
    subst b
    have hxy : x = y := Subtype.ext (smul_left_cancel a he')
    subst y
    rfl
  have hcardB : Nat.card D = B.card := by
    simp only [D, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcardSupport : Nat.card g.val.support = g.val.support.card :=
    (Nat.card_eq_fintype_card).trans (Fintype.card_coe _)
  simpa only [Nat.card_prod, hCcard, hcardB, hcardSupport] using
    Nat.card_le_card_of_injective f hf

/-- The subgroup generated by the allowed permutations supported on a set. -/
def supportGenerated {X : Type*} [Fintype X] [DecidableEq X]
    (A : Set (Perm X)) (S : Finset X) : Subgroup (Perm X) :=
  Subgroup.closure {g | g ∈ A ∧ g.support ⊆ S}

/-- Enlarging the allowed support enlarges the generated subgroup. -/
theorem supportGenerated_mono {X : Type*} [Fintype X] [DecidableEq X]
    (A : Set (Perm X)) {S T : Finset X} (hST : S ⊆ T) :
    supportGenerated A S ≤ supportGenerated A T :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, hg.2.trans hST⟩

/-- The support-generated subgroup fixes every point outside its allowed
support. -/
theorem supportGenerated_le_fixingSubgroup {X : Type*} [Fintype X] [DecidableEq X]
    (A : Set (Perm X)) (S : Finset X) :
    supportGenerated A S ≤ fixingSubgroup (Perm X) (S : Set X)ᶜ := by
  rw [supportGenerated, Subgroup.closure_le]
  intro g hg
  exact (mem_fixingSubgroup_iff _).mpr fun x hx =>
    notMem_support.mp (fun h => hx (hg.2 h))

/-- The support-generated subgroup preserves its allowed support. -/
theorem supportGenerated_le_stabilizer {X : Type*} [Fintype X] [DecidableEq X]
    (A : Set (Perm X)) (S : Finset X) :
    supportGenerated A S ≤ stabilizer (Perm X) (S : Set X) := by
  rw [supportGenerated, Subgroup.closure_le]
  intro g hg
  apply (mem_stabilizer_set_iff_smul_set_subset (S : Set X).toFinite).mpr
  rintro _ ⟨x, hx, rfl⟩
  change g x ∈ (S : Set X)
  by_contra hgx
  have hfix : g (g x) = g x := notMem_support.mp (fun hs => hgx (hg.2 hs))
  rw [g.injective hfix] at hgx
  exact hgx hx

/-- Conjugation by a permutation carries a support-generated subgroup into
the supported subgroup on the translated set. -/
theorem supportGenerated_conj_le {X : Type*} [Fintype X] [DecidableEq X]
    {A : Set (Perm X)} (g : Perm X) (S : Finset X)
    (hconj : ∀ a ∈ A, g * a * g⁻¹ ∈ A) :
    (supportGenerated A S).map (MulAut.conj g).toMonoidHom ≤
      supportGenerated A (S.map g.toEmbedding) := by
  rw [supportGenerated, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨a, ha, rfl⟩
  apply Subgroup.subset_closure
  change g * a * g⁻¹ ∈ A ∧ (g * a * g⁻¹).support ⊆ S.map g.toEmbedding
  refine ⟨hconj a ha.1, ?_⟩
  rw [support_conj]
  exact Finset.map_subset_map.mpr ha.2

private theorem orbit_supportGenerated_union_map {X : Type*} [Fintype X] [DecidableEq X]
    {A : Set (Perm X)} {S : Finset X} {x : X} {g : Perm X}
    (hS : orbit (supportGenerated A S) x = (S : Set X))
    (hconj : ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hoverlap : (S ∩ S.map g.toEmbedding).Nonempty) :
    orbit (supportGenerated A (S ∪ S.map g.toEmbedding)) x =
      (↑(S ∪ S.map g.toEmbedding) : Set X) := by
  let U := S ∪ S.map g.toEmbedding
  let H := supportGenerated A U
  have hx : x ∈ S := by
    rw [← Finset.mem_coe, ← hS]
    exact mem_orbit_self x
  have hSsub : S ⊆ U := Finset.subset_union_left
  have hGsub : S.map g.toEmbedding ⊆ U := Finset.subset_union_right
  have hSmem (y : X) (hy : y ∈ S) : y ∈ orbit H x := by
    have hy' : y ∈ orbit (supportGenerated A S) x := by rw [hS]; exact hy
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp hy'
    exact mem_orbit_iff.mpr ⟨⟨a.val, supportGenerated_mono A hSsub a.property⟩, ha⟩
  apply Set.Subset.antisymm
  · rintro y ⟨a, rfl⟩
    exact (mem_stabilizer_set' (U : Set X).toFinite).mp
      (supportGenerated_le_stabilizer A U a.property) (hSsub hx)
  · obtain ⟨z, hz⟩ := hoverlap
    have hzS := (Finset.mem_inter.mp hz).1
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hz).2
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hSmem y hy
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      have hoff : y' ∈ orbit (supportGenerated A S) z' := by
        have hz'mem : z' ∈ orbit (supportGenerated A S) x := by rw [hS]; exact hz'
        rw [orbit_eq_iff.mpr hz'mem, hS]
        exact hy'
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp hoff
      let b : H := ⟨g * a.val * g⁻¹,
        supportGenerated_mono A hGsub (supportGenerated_conj_le g S hconj
          ⟨a.val, a.property, rfl⟩)⟩
      have hb : b • g z' = g y' := by
        change (g * a.val * g⁻¹) (g z') = g y'
        change a.val z' = y' at ha
        have hi : g⁻¹ (g z') = z' := g.symm_apply_apply z'
        simpa only [mul_apply, hi] using congrArg g ha
      rw [← orbit_eq_iff.mpr (hSmem (g z') hzS)]
      exact mem_orbit_iff.mpr ⟨b, hb⟩

/-- A minimal transitive support enlargement adds a block if the new points
are fewer than the old points. -/
theorem isBlock_fresh_support_of_minimal_transitive_extension {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {S T : Finset X} {x : X}
    (hST : S ⊆ T) (hS : orbit (supportGenerated A S) x = (S : Set X))
    (hsmall : (T \ S).card < S.card)
    (hconj : ∀ g ∈ supportGenerated A T, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hmin : ∀ U : Finset X, S ⊂ U → orbit (supportGenerated A U) x = (U : Set X) →
      (T \ S).card ≤ (U \ S).card) :
    IsBlock (supportGenerated A T) (↑(T \ S) : Set X) := by
  rw [isBlock_iff_smul_eq_of_mem]
  intro g y hy hgy
  change y ∈ T \ S at hy
  change g.val y ∈ T \ S at hgy
  let R := S.map g.val.toEmbedding
  have hTmap : T.map g.val.toEmbedding = T := by
    apply Finset.coe_inj.mp
    rw [← smul_coe_finset_eq_map]
    exact mem_stabilizer_iff.mp (supportGenerated_le_stabilizer A T g.property)
  have hRT : R ⊆ T := by
    rw [← hTmap]
    exact Finset.map_subset_map.mpr hST
  have hdiff : R \ S ⊆ T \ S := Finset.sdiff_subset_sdiff_left S hRT
  have hmiss : g.val y ∉ R := by
    intro hyR
    obtain ⟨z, hz, hem⟩ := Finset.mem_map.mp hyR
    exact (Finset.mem_sdiff.mp hy).2 (g.val.injective hem ▸ hz)
  have hlt : (R \ S).card < (T \ S).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hdiff, fun he =>
      hmiss (Finset.mem_sdiff.mp (he ▸ hgy)).1⟩)
  have hRS : R = S := by
    by_contra hne
    have hRcard : R.card = S.card := Finset.card_map _
    have hoverlap : (S ∩ R).Nonempty := by
      by_contra hn
      have hdisjoint : Disjoint S R := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hn)
      have he : R \ S = R := Finset.sdiff_eq_self_iff_disjoint.mpr hdisjoint.symm
      rw [he, hRcard] at hlt
      exact (not_lt_of_ge hsmall.le) hlt
    let U := S ∪ R
    have hproper : S ⊂ U := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.subset_union_left, fun he => hne ?_⟩
      have hRsub : R ⊆ S := he.symm ▸ Finset.subset_union_right
      exact Finset.eq_of_subset_of_card_le hRsub hRcard.ge
    have hU : orbit (supportGenerated A U) x = (U : Set X) :=
      orbit_supportGenerated_union_map hS (hconj g.val g.property) hoverlap
    have he : U \ S = R \ S := by
      ext z
      by_cases hz : z ∈ S <;> simp [U, hz]
    exact (not_lt_of_ge (he ▸ hmin U hproper hU)) hlt
  rw [smul_coe_finset_eq_map, Finset.map_sdiff, hTmap, ← show R = S.map g.val.toEmbedding from rfl,
    hRS]

/-- A minimal transitive enlargement adds at most `q` points when its
prime-order generators have at most `q` nontrivial cycles. -/
theorem card_sdiff_le_of_minimal_transitive_extension {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {S T : Finset X} {x : X}
    {p q : ℕ} (hp : p.Prime) (hST : S ⊂ T)
    (hS : orbit (supportGenerated A S) x = (S : Set X))
    (hT : orbit (supportGenerated A T) x = (T : Set X))
    (hsmall : (T \ S).card < S.card)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    (hconj : ∀ g ∈ supportGenerated A T, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hmin : ∀ U : Finset X, S ⊂ U → orbit (supportGenerated A U) x = (U : Set X) →
      (T \ S).card ≤ (U \ S).card) :
    (T \ S).card ≤ q := by
  let D := T \ S
  have hD : IsBlock (supportGenerated A T) (D : Set X) :=
    isBlock_fresh_support_of_minimal_transitive_extension
      (Finset.ssubset_iff_subset_ne.mp hST).1 hS hsmall hconj hmin
  have hm : ∃ a ∈ A, a.support ⊆ T ∧ a • (D : Set X) ≠ D := by
    by_contra! h
    have hcl : supportGenerated A T ≤ stabilizer (Perm X) (D : Set X) := by
      rw [supportGenerated, Subgroup.closure_le]
      intro a ha
      exact mem_stabilizer_iff.mpr (h a ha.1 ha.2)
    obtain ⟨y, hyT, hyS⟩ := (Finset.ssubset_iff_of_subset
      (Finset.ssubset_iff_subset_ne.mp hST).1).mp hST
    have hy : y ∈ orbit (supportGenerated A T) x := by rw [hT]; exact hyT
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hy
    have hgy : g.val⁻¹ • y = x := by
      change g⁻¹ • y = x
      rw [← hg, inv_smul_smul]
    have hxD : x ∈ D := by
      have hgyD := (mem_stabilizer_set' (D : Set X).toFinite).mp (hcl (g⁻¹).property)
        (show y ∈ D from Finset.mem_sdiff.mpr ⟨hyT, hyS⟩)
      change g.val⁻¹ • y ∈ (D : Set X) at hgyD
      rwa [hgy] at hgyD
    have hxS : x ∈ S := by
      rw [← Finset.mem_coe, ← hS]
      exact mem_orbit_self x
    exact (Finset.mem_sdiff.mp hxD).2 hxS
  obtain ⟨a, ha, haT, haD⟩ := hm
  let g : supportGenerated A T := ⟨a, Subgroup.subset_closure ⟨ha, haT⟩⟩
  have hg : orderOf g = p := (Subgroup.orderOf_coe g).symm.trans (hmotion a ha).1
  have hle := orderOf_mul_card_le_support_of_block_moved hD (hg.symm ▸ hp)
    (show g • (D : Set X) ≠ D from haD)
  rw [hg] at hle
  exact Nat.le_of_mul_le_mul_left (hle.trans (hmotion a ha).2) hp.pos

/-- A normal subgroup orbit of size at least `p` is already an orbit of the
whole group if it is generated by order-`p` elements of motion below `p²`. -/
theorem orbit_eq_of_normal_of_prime_generator_support {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {K : Subgroup (Perm X)}
    (hK : Subgroup.closure A = K) {p : ℕ} (hp : p.Prime)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card < p ^ 2)
    (N : Subgroup K) [N.Normal] (x : X) (hx : p ≤ Nat.card (orbit N x)) :
    orbit N x = orbit K x := by
  classical
  let D := (orbit N x).toFinite.toFinset
  have hD : (D : Set X) = orbit N x := Set.Finite.coe_toFinset _
  have hcard : D.card = Nat.card (orbit N x) := by
    rw [← hD, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hblock : IsBlock K (D : Set X) := hD.symm ▸ IsBlock.orbit_of_normal x
  have hstab : K ≤ stabilizer (Perm X) (D : Set X) := by
    rw [← hK, Subgroup.closure_le]
    intro a ha
    let g : K := ⟨a, hK ▸ Subgroup.subset_closure ha⟩
    apply mem_stabilizer_iff.mpr
    change g • (D : Set X) = D
    by_contra hmove
    have hg : orderOf g = p := (Subgroup.orderOf_coe g).symm.trans (hmotion a ha).1
    have hle := orderOf_mul_card_le_support_of_block_moved hblock (hg.symm ▸ hp) hmove
    rw [hg, hcard] at hle
    exact (not_le_of_gt (hmotion a ha).2) (by
      rw [pow_two]
      exact (Nat.mul_le_mul_left p hx).trans hle)
  apply Set.Subset.antisymm
  · rintro y ⟨g, rfl⟩
    exact mem_orbit_iff.mpr ⟨g.val, rfl⟩
  · rintro y ⟨g, rfl⟩
    rw [← hD]
    have hxD : x ∈ (D : Set X) := by rw [hD]; exact mem_orbit_self x
    exact (mem_stabilizer_set' (D : Set X).toFinite).mp (hstab g.property) hxD

private theorem exists_small_transitive_support_extension {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {S : Finset X} {x : X}
    (hconj : ∀ g ∈ Subgroup.closure A, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hS : orbit (supportGenerated A S) x = (S : Set X))
    {p q : ℕ} (hp : p.Prime) (hqp : q < p) (hlarge : p ≤ S.card)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    (hcross : ∃ a ∈ A, a.support.card ≤ S.card ∧ ∃ y ∈ S, a y ∉ S) :
    ∃ T : Finset X, S ⊂ T ∧ orbit (supportGenerated A T) x = (T : Set X) ∧
      (T \ S).card < S.card := by
  classical
  have hx : x ∈ (S : Set X) := by rw [← hS]; exact mem_orbit_self x
  obtain ⟨a, ha, haCard, y, hy, hay⟩ := hcross
  let B : Set (Perm X) := {g | g ∈ A ∧ g.support ⊆ S} ∪ {a}
  let K := Subgroup.closure B
  let T := (orbit K x).toFinite.toFinset
  have hT : (T : Set X) = orbit K x := Set.Finite.coe_toFinset _
  have hBA : B ⊆ A := by
    intro g hg
    rcases hg with hg | hg
    · exact hg.1
    · exact (Set.mem_singleton_iff.mp hg).symm ▸ ha
  have hKA : K ≤ Subgroup.closure A := Subgroup.closure_mono hBA
  have hSK : supportGenerated A S ≤ K :=
    Subgroup.closure_mono fun _ h => Or.inl h
  let aK : K := ⟨a, Subgroup.subset_closure (Or.inr (Set.mem_singleton a))⟩
  have hST : S ⊆ T := by
    intro z hz
    have hzS : z ∈ orbit (supportGenerated A S) x := by rw [hS]; exact hz
    rw [← Finset.mem_coe, hT]
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hzS
    exact mem_orbit_iff.mpr ⟨⟨g.val, hSK g.property⟩, hg⟩
  have hTproper : S ⊂ T := by
    apply (Finset.ssubset_iff_of_subset hST).mpr
    refine ⟨a • y, ?_, hay⟩
    rw [← Finset.mem_coe, hT]
    exact mapsTo_smul_orbit aK x (show y ∈ orbit K x by
      rw [← hT]; exact hST hy)
  let N := Subgroup.normalClosure ((supportGenerated A S).subgroupOf K : Set K)
  have hSN : (S : Set X) ⊆ orbit N x := by
    intro z hz
    rw [← hS] at hz
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hz
    let gK : K := ⟨g.val, hSK g.property⟩
    exact mem_orbit_iff.mpr ⟨⟨gK, Subgroup.subset_normalClosure g.property⟩, hg⟩
  have hNlarge : p ≤ Nat.card (orbit N x) := by
    apply hlarge.trans
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (Set.inclusion hSN) (Set.inclusion_injective hSN)
  have hNB : orbit N x = orbit K x :=
    orbit_eq_of_normal_of_prime_generator_support rfl hp
      (fun g hg => ⟨(hmotion g (hBA hg)).1, (hmotion g (hBA hg)).2.trans_lt (by
        rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hqp hp.pos)⟩) N x hNlarge
  have hNle : N.map K.subtype ≤ supportGenerated A T := by
    rw [Subgroup.map_le_iff_le_comap]
    change Subgroup.normalClosure ((supportGenerated A S).subgroupOf K : Set K) ≤ _
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro g hg
    obtain ⟨b, hb, hbg⟩ := Group.mem_conjugatesOfSet_iff.mp hg
    obtain ⟨c, rfl⟩ := isConj_iff.mp hbg
    change c.val * b.val * c.val⁻¹ ∈ supportGenerated A T
    have hmap : S.map c.val.toEmbedding ⊆ T := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      rw [← Finset.mem_coe, hT]
      exact mapsTo_smul_orbit c x (by rw [← hT]; exact hST hw)
    exact supportGenerated_mono A hmap (supportGenerated_conj_le c.val S
      (hconj c.val (hKA c.property)) ⟨b.val, hb, rfl⟩)
  have hTorbit : orbit (supportGenerated A T) x = (T : Set X) := by
    apply Set.Subset.antisymm
    · rintro z ⟨g, rfl⟩
      exact (mem_stabilizer_set' (T : Set X).toFinite).mp
        (supportGenerated_le_stabilizer A T g.property) (hST hx)
    · rw [hT, ← hNB]
      rintro z ⟨g, rfl⟩
      exact mem_orbit_iff.mpr ⟨⟨g.val.val, hNle ⟨g.val, g.property, rfl⟩⟩, rfl⟩
  have hTsub : T ⊆ S ∪ a.support := by
    have hKU : K ≤ supportGenerated A (S ∪ a.support) := by
      change Subgroup.closure B ≤ _
      rw [Subgroup.closure_le]
      intro g hg
      apply Subgroup.subset_closure
      refine ⟨hBA hg, ?_⟩
      rcases hg with hg | hg
      · exact hg.2.trans Finset.subset_union_left
      · rw [Set.mem_singleton_iff.mp hg]
        exact Finset.subset_union_right
    intro z hz
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (show z ∈ orbit K x from hT ▸ hz)
    exact (mem_stabilizer_set' ((S ∪ a.support : Finset X) : Set X).toFinite).mp
      (supportGenerated_le_stabilizer A _ (hKU g.property)) (Finset.mem_union_left _ hx)
  have hcard : (T \ S).card ≤ (a.support \ S).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzT, hzS⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (hTsub hzT)).resolve_left hzS, hzS⟩
  have hyA : y ∈ a.support := by
    apply mem_support.mpr
    intro he
    apply hay
    rwa [he]
  have hcardA : (a.support \ S).card < a.support.card :=
    Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr
      ⟨Finset.sdiff_subset, fun he => (Finset.mem_sdiff.mp (he.symm ▸ hyA)).2 hy⟩)
  exact ⟨T, hTproper, hTorbit, (hcard.trans_lt hcardA).trans_le haCard⟩

/-- A transitive support extends by at most `q` points if an allowed generator
of motion at most the old support size moves a point outside. The allowed
generators are conjugation-stable and have at most `q < p` nontrivial cycles. -/
theorem exists_transitive_support_extension {X : Type*}
    [Fintype X] [DecidableEq X] {A : Set (Perm X)} {S : Finset X} {x : X}
    (hconj : ∀ g ∈ Subgroup.closure A, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hS : orbit (supportGenerated A S) x = (S : Set X))
    {p q : ℕ} (hp : p.Prime) (hqp : q < p) (hlarge : p ≤ S.card)
    (hmotion : ∀ a ∈ A, orderOf a = p ∧ a.support.card ≤ p * q)
    (hcross : ∃ a ∈ A, a.support.card ≤ S.card ∧ ∃ y ∈ S, a y ∉ S) :
    ∃ T : Finset X, S ⊂ T ∧ orbit (supportGenerated A T) x = (T : Set X) ∧
      (T \ S).card ≤ q := by
  classical
  obtain ⟨U, hU, hUorbit, hUcard⟩ :=
    exists_small_transitive_support_extension hconj hS hp hqp hlarge hmotion hcross
  let P (k : ℕ) := ∃ T : Finset X, S ⊂ T ∧
    orbit (supportGenerated A T) x = (T : Set X) ∧ (T \ S).card = k
  have he : ∃ k, P k := ⟨_, U, hU, hUorbit, rfl⟩
  obtain ⟨T, hT, hTorbit, hTcard⟩ := Nat.find_spec he
  have hmin (V : Finset X) (hV : S ⊂ V) (hVorbit : orbit (supportGenerated A V) x = (V : Set X)) :
      (T \ S).card ≤ (V \ S).card := by
    rw [hTcard]
    exact Nat.find_min' he ⟨V, hV, hVorbit, rfl⟩
  refine ⟨T, hT, hTorbit, card_sdiff_le_of_minimal_transitive_extension hp hT hS hTorbit
    ((hmin U hU hUorbit).trans_lt hUcard) hmotion ?_ hmin⟩
  intro g hg
  exact hconj g (Subgroup.closure_mono (fun _ hg' => hg'.1) hg)

/-- A proper support of size at least two on which the supported generators
are transitive makes the containing primitive action doubly transitive. -/
theorem is_two_pretransitive_of_transitive_support {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (hG : IsPreprimitive G X) {A : Set (Perm X)} (hA : A ⊆ G)
    {S : Finset X} {x : X} (hS : orbit (supportGenerated A S) x = (S : Set X))
    (hsize : 2 ≤ S.card) (hproper : (S : Set X) ≠ Set.univ) :
    IsMultiplyPretransitive G X 2 := by
  let s := (S : Set X)ᶜ
  have hs : 0 < s.ncard := Set.ncard_pos s.toFinite |>.mpr (Set.nonempty_compl.mpr hproper)
  have hcard : s.ncard + S.card = Nat.card X := by
    rw [show S.card = sᶜ.ncard from by simp [s], Set.ncard_add_ncard_compl]
  apply hG.is_two_pretransitive (s := s) (n := s.ncard - 1) (by omega) (by omega)
  constructor
  intro a b
  have ha : a.val ∈ orbit (supportGenerated A S) x := by
    rw [hS]
    simpa [s] using (SubMulAction.mem_ofFixingSubgroup_iff G).mp a.property
  have hb : b.val ∈ orbit (supportGenerated A S) x := by
    rw [hS]
    simpa [s] using (SubMulAction.mem_ofFixingSubgroup_iff G).mp b.property
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbit_eq_iff.mpr ha ▸ hb)
  have hgG : g.val ∈ G := (Subgroup.closure_le G).mpr (fun _ h => hA h.1) g.property
  let g' : G := ⟨g.val, hgG⟩
  have hg' : g' ∈ fixingSubgroup G s := by
    apply (mem_fixingSubgroup_iff _).mpr
    intro y hy
    exact (mem_fixingSubgroup_iff _).mp (supportGenerated_le_fixingSubgroup A S g.property) y hy
  exact ⟨⟨g', hg'⟩, Subtype.ext hg⟩

end Erdos1163

/-- info: 'Erdos1163.exists_generator_moves_outside_of_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_generator_moves_outside_of_mem_orbit

/-- info: 'Erdos1163.exists_generator_moves_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_generator_moves_outside

/-- info: 'Erdos1163.exists_conjugate_moves_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_conjugate_moves_outside

/-- info: 'Erdos1163.isBlock_fresh_support_of_minimal_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.isBlock_fresh_support_of_minimal_extension

/-- info: 'Erdos1163.orderOf_mul_card_le_support_of_block_moved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.orderOf_mul_card_le_support_of_block_moved

/-- info: 'Erdos1163.isBlock_fresh_support_of_minimal_transitive_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.isBlock_fresh_support_of_minimal_transitive_extension

/-- info: 'Erdos1163.card_sdiff_le_of_minimal_transitive_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.card_sdiff_le_of_minimal_transitive_extension

/-- info: 'Erdos1163.orbit_eq_of_normal_of_prime_generator_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.orbit_eq_of_normal_of_prime_generator_support

/-- info: 'Erdos1163.exists_transitive_support_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_transitive_support_extension

/-- info: 'Erdos1163.is_two_pretransitive_of_transitive_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.is_two_pretransitive_of_transitive_support

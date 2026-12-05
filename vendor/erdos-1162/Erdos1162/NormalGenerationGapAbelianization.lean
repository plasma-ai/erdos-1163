module

public import Erdos1162.NormalGenerationExcess
public import Erdos1162.RelativeBurnsideExact
public import Mathlib.GroupTheory.Abelianization.Defs
import Erdos1162.DegreeEightOrdinaryRank
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-!
# Abelianization of binary groups under a normal generation gap

For a finite 2-group `G`, `card_abelianization_sq_ker` shows that the kernel of squaring on the
abelianization has order `2^(rank G)`. If every proper normal subgroup needs fewer than `rank G`
normal generators, `abelianization_sq_eq_one_of_normalGenerationGap` shows that every square in the
abelianization is trivial, so the abelianization has that same order and every rank-preserving
quotient has kernel contained in the commutator subgroup. The excess-one versions assume that only
`G` itself can need more than `n/4` normal generators at reference degree `n`.
-/

public section

open scoped commutatorElement

namespace Erdos1162.BinaryNormalF

/-- The abelianization of a finite group is a quotient of it, hence finite. -/
local instance {G : Type} [Group G] [Finite G] : Finite (Abelianization G) :=
  inferInstanceAs (Finite (G ⧸ commutator G))

/-- In a commutative group the relative denominator of the whole group is the
subgroup of squares. -/
private theorem denominator_top_eq_squares (A : Type*) [CommGroup A] :
    relativeBurnsideDenominator (⊤ : Subgroup A) = (powMonoidHom (α := A) 2).range := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ (⟨⟨a, b⟩, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨1, ?_⟩
      rw [map_one, eq_comm, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    · exact ⟨(b : A), rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact Subgroup.subset_normalClosure (Or.inr ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩)

/-- For a finite binary group, the kernel of squaring on the abelianization has
`2 ^ rank` elements. -/
theorem card_abelianization_sq_ker {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    Nat.card (powMonoidHom (α := Abelianization G) 2).ker = 2 ^ Group.rank G := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have hof : Function.Surjective (Abelianization.of (G := G)) := QuotientGroup.mk_surjective
  have hcomm : (Abelianization.of (G := G)).ker ≤ relativeBurnsideDenominator ⊤ := by
    rw [Abelianization.ker_of, commutator_def]
    exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
  have himage : (relativeBurnsideDenominator (⊤ : Subgroup G)).map Abelianization.of =
      (powMonoidHom (α := Abelianization G) 2).range := by
    rw [map_relativeBurnsideDenominator_of_surjective _ hof ⊤, Subgroup.map_top_of_surjective _ hof]
    exact denominator_top_eq_squares _
  have hidx : (powMonoidHom (α := Abelianization G) 2).range.index = 2 ^ Group.rank G := by
    rw [← himage, ← Subgroup.index_comap_of_surjective _ hof, Subgroup.comap_map_eq_self hcomm,
      ← Subgroup.relIndex_top_right, relativeBurnside_relIndex_eq_pow_normalGen hG,
      normalGenerationNumber_top_eq_rank]
  have hker := Subgroup.card_ker_mul_card_range (powMonoidHom (α := Abelianization G) 2)
  have hrange := (powMonoidHom (α := Abelianization G) 2).range.card_mul_index
  rw [← hidx]
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (powMonoidHom (α := Abelianization G)
    2).range)) ?_
  rw [hker, mul_comm, hrange]

/-- In a finite binary group, the squaring kernel of the abelianization needs as
many normal generators as the group needs generators. -/
private theorem normalGen_abelianization_sq_ker {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) :
    normalGenerationNumber (powMonoidHom (α := Abelianization G) 2).ker = Group.rank G := by
  have hof : Function.Surjective (Abelianization.of (G := G)) := QuotientGroup.mk_surjective
  have hA : IsPGroup 2 (Abelianization G) := hG.of_surjective _ hof
  have hbot : relativeBurnsideDenominator (powMonoidHom (α := Abelianization G) 2).ker = ⊥ := by
    refine le_bot_iff.mp (Subgroup.normalClosure_le_normal ?_)
    rintro _ (⟨⟨a, b⟩, rfl⟩ | ⟨b, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    · exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp b.property)
  have h := relativeBurnside_relIndex_eq_pow_normalGen hA
    (powMonoidHom (α := Abelianization G) 2).ker
  rw [hbot, Subgroup.relIndex_bot_left, card_abelianization_sq_ker hG] at h
  exact (Nat.pow_right_injective le_rfl h).symm

/-- If every proper normal subgroup of a finite binary group needs fewer normal
generators than the rank of the group, then every square in its abelianization is trivial. -/
theorem abelianization_sq_eq_one_of_normalGenerationGap {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G)
    (hgap : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → normalGenerationNumber N < Group.rank G) :
    ∀ a : Abelianization G, a ^ 2 = 1 := by
  classical
  intro a
  by_contra ha
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Abelianization G)
  obtain ⟨i, hi⟩ : ∃ i, (e a i) ^ 2 ≠ 1 := by
    by_contra! h
    apply ha
    apply e.injective
    rw [map_pow, map_one]
    exact funext h
  let C := Multiplicative (ZMod (n i))
  let B := (j : {j // j ≠ i}) → Multiplicative (ZMod (n j))
  let split : ((j : ι) → Multiplicative (ZMod (n j))) ≃* C × B :=
    { Equiv.piSplitAt i _ with map_mul' := fun _ _ => rfl }
  let f := Abelianization.of (G := G)
  have hf : Function.Surjective f := QuotientGroup.mk_surjective
  let q := (e.trans split).toMonoidHom.comp f
  have hq : Function.Surjective q := (e.trans split).surjective.comp hf
  have hP := hG.of_surjective q hq
  have : Finite (C × B) := Finite.of_surjective q hq
  have hfst : Function.Surjective (MonoidHom.fst C B) := fun c => ⟨(c, 1), rfl⟩
  have : Finite C := Finite.of_surjective _ hfst
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC := hP.of_surjective _ hfst
  obtain ⟨k, hk⟩ := hC.exists_orderOf_eq_pow (Multiplicative.ofAdd (1 : ZMod (n i)))
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at hk
  have hk₁ : k ≠ 0 := by
    intro h
    rw [h, pow_zero] at hk
    exact (lt_irrefl 1) (hk ▸ hn i)
  have hk₂ : k ≠ 1 := by
    intro h
    rw [h, pow_one] at hk
    apply hi
    apply orderOf_dvd_iff_pow_eq_one.mp
    have hc : Nat.card C = 2 := (Nat.card_zmod (n i)).trans hk
    calc
      orderOf (e a i) ∣ Nat.card C := orderOf_dvd_natCard _
      _ ∣ 2 := by rw [hc]
  have hcard : 4 ∣ Nat.card C := by
    change 4 ∣ Nat.card (ZMod (n i))
    rw [Nat.card_zmod, hk]
    exact pow_dvd_pow 2 (show 2 ≤ k by omega)
  let s := powMonoidHom (α := C) 2
  let t := powMonoidHom (α := B) 2
  let u := powMonoidHom (α := C) 4
  let M := s.range.prod (⊤ : Subgroup B)
  have hprod (R : Subgroup C) :
      relativeBurnsideDenominator (R.prod (⊤ : Subgroup B)) =
        (R.map s).prod t.range := by
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
    · rintro x (⟨⟨a, b⟩, rfl⟩ | ⟨b, rfl⟩)
      · change ⁅a, (b : C × B)⁆ ∈ (R.map s).prod t.range
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a (b : C × B))]
        exact Subgroup.one_mem _
      · exact ⟨⟨b.val.1, b.property.1, rfl⟩, ⟨b.val.2, rfl⟩⟩
    · rintro x ⟨⟨c, hc, hcx⟩, ⟨b, hbx⟩⟩
      have hx : (c, b) ^ 2 = x := Prod.ext hcx hbx
      rw [← hx]
      exact Subgroup.subset_normalClosure (Or.inr ⟨⟨(c, b), ⟨hc, Subgroup.mem_top _⟩⟩, rfl⟩)
  have hdenTop : relativeBurnsideDenominator (⊤ : Subgroup (C × B)) =
      s.range.prod t.range := by
    simpa only [Subgroup.top_prod_top, ← s.range_eq_map] using hprod (⊤ : Subgroup C)
  have hcomp : s.comp s = u := by
    apply MonoidHom.ext
    intro c
    exact (pow_mul c 2 2).symm
  have hdenM : relativeBurnsideDenominator M = u.range.prod t.range := by
    simpa only [← MonoidHom.range_comp, hcomp] using hprod s.range
  have htwo : s.range.index = 2 := by
    exact (IsCyclic.index_powMonoidHom_range C 2).trans
      (Nat.gcd_eq_right (dvd_trans (by decide : 2 ∣ 4) hcard))
  have hfour : u.range.index = 4 :=
    (IsCyclic.index_powMonoidHom_range C 4).trans (Nat.gcd_eq_right hcard)
  have hMidx : M.index = 2 := by
    change (s.range.prod (⊤ : Subgroup B)).index = 2
    rw [Subgroup.index_prod, Subgroup.index_top, mul_one, htwo]
  -- Replacing the cyclic factor by its squares leaves its relative index equal to two.
  have hrel : (relativeBurnsideDenominator M).relIndex M =
      (relativeBurnsideDenominator (⊤ : Subgroup (C × B))).relIndex ⊤ := by
    have h := Subgroup.relIndex_mul_index (relativeBurnsideDenominator_le M)
    rw [hMidx, hdenM, Subgroup.index_prod, hfour] at h
    rw [hdenM, Subgroup.relIndex_top_right, hdenTop, Subgroup.index_prod, htwo]
    omega
  have hker : q.ker ≤ relativeBurnsideDenominator ⊤ := by
    have hcomm : commutator G ≤ relativeBurnsideDenominator ⊤ := by
      rw [commutator_def]
      exact commutator_le_relativeBurnsideDenominator ⊤ ⊤
    intro g hg
    apply hcomm
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    apply (e.trans split).injective
    rw [map_one]
    exact MonoidHom.mem_ker.mp hg
  have : Group.IsNilpotent G := hG.isNilpotent
  have htop : (relativeBurnsideDenominator (⊤ : Subgroup (C × B))).relIndex ⊤ =
      2 ^ Group.rank G := by
    rw [← Subgroup.map_top_of_surjective q hq,
      ← map_relativeBurnsideDenominator_of_surjective q hq, Subgroup.relIndex_map_map,
      sup_of_le_left hker, top_sup_eq, relativeBurnside_relIndex_eq_pow_normalGen hG,
      normalGenerationNumber_top_eq_rank]
  have hMrank : normalGenerationNumber M = Group.rank G := by
    exact Nat.pow_right_injective le_rfl
      ((relativeBurnside_relIndex_eq_pow_normalGen hP M).symm.trans (hrel.trans htop))
  let N := M.comap q
  let : N.Normal := (inferInstance : M.Normal).comap q
  have hN : N ≠ ⊤ := by
    intro h
    have hidx : N.index = 2 := (Subgroup.index_comap_of_surjective _ hq).trans hMidx
    rw [h, Subgroup.index_top] at hidx
    contradiction
  have hgen := normalGenerationNumber_map_le q hq N
  rw [show N.map q = M from Subgroup.map_comap_eq_self_of_surjective hq M, hMrank] at hgen
  exact (not_lt_of_ge hgen) (hgap N inferInstance hN)

/-- A finite binary group whose abelianization has exponent two has an
abelianization with `2 ^ rank` elements. -/
theorem card_abelianization_of_sq_eq_one {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hexp : ∀ a : Abelianization G, a ^ 2 = 1) :
    Nat.card (Abelianization G) = 2 ^ Group.rank G := by
  have hall : (powMonoidHom (α := Abelianization G) 2).ker = ⊤ :=
    eq_top_iff.mpr fun a _ => MonoidHom.mem_ker.mpr (hexp a)
  rw [← card_abelianization_sq_ker hG, hall, Subgroup.card_top]

/-- A quotient of a finite binary group with exponent-two abelianization and the
same rank only kills commutators. -/
theorem ker_le_commutator_of_rank_eq {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
    (hG : IsPGroup 2 G) (q : G →* Q) (hq : Function.Surjective q)
    (hexp : ∀ a : Abelianization G, a ^ 2 = 1) (hrank : Group.rank Q = Group.rank G) :
    q.ker ≤ commutator G := by
  have hmap : Function.Surjective (Abelianization.map q) := by
    intro b
    obtain ⟨y, rfl⟩ : ∃ y, Abelianization.of y = b := QuotientGroup.mk_surjective b
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨Abelianization.of x, Abelianization.map_of q x⟩
  have hexpQ : ∀ b : Abelianization Q, b ^ 2 = 1 := by
    intro b
    obtain ⟨a, rfl⟩ := hmap b
    rw [← map_pow, hexp a, map_one]
  have hsize : Nat.card (Abelianization G) ≤ Nat.card (Abelianization Q) := by
    rw [card_abelianization_of_sq_eq_one (hG.of_surjective q hq) hexpQ,
      card_abelianization_of_sq_eq_one hG hexp, hrank]
  have hbij := hmap.bijective_of_nat_card_le hsize
  intro k hk
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  apply hbij.1
  rw [Abelianization.map_of, MonoidHom.mem_ker.mp hk, map_one, map_one]

/-- Under excess one, the abelianization of a finite binary group has exponent
two. -/
theorem abelianization_sq_eq_one_of_excess_one {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : IsPGroup 2 G) (hexcess : HasExcess G n 1)
    (honly : ∀ N : Subgroup G, N.Normal → (n : ℝ) / 4 < normalGenerationNumber N → N = ⊤) :
    ∀ a : Abelianization G, a ^ 2 = 1 := by
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨V, hV, hVgen⟩ := hexcess.1
  rw [Nat.cast_one] at hVgen
  have hVtop : V = ⊤ := honly V hV (by rw [hVgen]; linarith)
  have hrank : (Group.rank G : ℝ) = (n : ℝ) / 4 + 1 := by
    rw [← normalGenerationNumber_top_eq_rank, ← hVtop, hVgen]
  refine abelianization_sq_eq_one_of_normalGenerationGap hG fun N hN hne => ?_
  have hsmall : (normalGenerationNumber N : ℝ) ≤ (n : ℝ) / 4 := by
    by_contra h
    exact hne (honly N hN (lt_of_not_ge h))
  have h : (normalGenerationNumber N : ℝ) < Group.rank G := by linarith
  exact_mod_cast h

/-- Under excess one, a normal subgroup of a finite binary group whose quotient
keeps the rank lies in the commutator subgroup. -/
theorem le_commutator_of_excess_one_rank_eq {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : IsPGroup 2 G) (hexcess : HasExcess G n 1)
    (honly : ∀ N : Subgroup G, N.Normal → (n : ℝ) / 4 < normalGenerationNumber N → N = ⊤)
    (N : Subgroup G) [N.Normal] (hrank : Group.rank (G ⧸ N) = Group.rank G) :
    N ≤ commutator G := by
  have h := ker_le_commutator_of_rank_eq hG (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) (abelianization_sq_eq_one_of_excess_one hG hexcess honly)
    hrank
  rwa [QuotientGroup.ker_mk'] at h

end Erdos1162.BinaryNormalF

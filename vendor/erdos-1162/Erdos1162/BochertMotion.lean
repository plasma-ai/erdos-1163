module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.Tactic.Choose
public import Erdos1162.BochertCommutator
public import Erdos1162.BochertNumerics

/-!
# Bochert motion bound for doubly transitive groups

`bochert_motion_of_two_pretransitive` shows that every nonidentity element `g` of a doubly
transitive permutation group on a finite set `X` that does not contain the alternating group
satisfies `|X| ≤ 10 |supp g|`, and `bochert_nat_card_motion_of_two_pretransitive` restates this with
the moved-point subtype. For a group `H` acting transitively on a finite set `Y`, a subset `A` with
`|A| < |Y|` and a point `y`, `bochert_exists_small_overlap` finds `h ∈ H` with `h • y ∉ A` and
`|A ∩ h⁻¹A| (|Y| - |A|) ≤ |A|^2`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MulAction Equiv

namespace Erdos1162

section Average

variable {H Y : Type*} [Group H] [Fintype H] [Fintype Y] [DecidableEq Y]
  [MulAction H Y] [IsPretransitive H Y]

omit [Fintype Y] in
/-- Each possible image of a point accounts for one coset of its stabilizer. -/
private theorem bochert_image_card (a : Y) (A : Finset Y) :
    (univ.filter fun h : H => h • a ∈ A).card =
      A.card * Nat.card (stabilizer H a) := by
  classical
  choose t ht using fun z : Y => exists_smul_eq H a z
  let e : {h : H // h • a ∈ A} ≃ A × stabilizer H a :=
    { toFun := fun h =>
        (⟨h.val • a, h.property⟩,
          ⟨(t (h.val • a))⁻¹ * h.val, by
            rw [mem_stabilizer_iff, mul_smul]
            calc
              _ = (t (h.val • a))⁻¹ • t (h.val • a) • a :=
                congrArg (fun z => (t (h.val • a))⁻¹ • z) (ht _).symm
              _ = a := inv_smul_smul _ _⟩)
      invFun := fun k =>
        ⟨t k.1.val * k.2.val, by
          rw [mul_smul, mem_stabilizer_iff.mp k.2.property, ht]
          exact k.1.property⟩
      left_inv := by
        intro h
        apply Subtype.ext
        change t (h.val • a) * ((t (h.val • a))⁻¹ * h.val) = h.val
        simp
      right_inv := by
        intro k
        have hk : (t k.1.val * k.2.val) • a = k.1.val := by
          rw [mul_smul, mem_stabilizer_iff.mp k.2.property, ht]
        apply Prod.ext
        · exact Subtype.ext hk
        · apply Subtype.ext
          change (t ((t k.1.val * k.2.val) • a))⁻¹ * (t k.1.val * k.2.val) = k.2.val
          rw [hk]
          simp }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card (α := A), Fintype.card_coe]

/-- Some transporter sending a given point outside `A` has small overlap
between `A` and its translate. The inequality uses integer counts. -/
theorem bochert_exists_small_overlap (A : Finset Y) (y : Y) (hA : A.card < Fintype.card Y) :
    ∃ h : H, h • y ∉ A ∧
      (A.filter fun a => h • a ∈ A).card * (Fintype.card Y - A.card) ≤ A.card ^ 2 := by
  classical
  let k := Nat.card (stabilizer H y)
  have hk : 0 < k := Nat.card_pos
  have hcard (a : Y) (B : Finset Y) :
      (univ.filter fun h : H => h • a ∈ B).card = B.card * k := by
    obtain ⟨h, hh⟩ := exists_smul_eq H a y
    rw [bochert_image_card a B, Nat.card_congr (stabilizerEquivStabilizer hh.symm).toEquiv]
  let good := univ.filter fun h : H => h • y ∉ A
  let cost (h : H) := (A.filter fun a => h • a ∈ A).card
  have hgood : good.card = (Fintype.card Y - A.card) * k := by
    simpa only [good, mem_compl, card_compl] using hcard y Aᶜ
  have hsum : ∑ h : H, cost h = A.card ^ 2 * k := by
    calc
      ∑ h : H, cost h = ∑ h : H, ∑ a ∈ A, if h • a ∈ A then 1 else 0 := by
        simp only [cost, sum_boole, Nat.cast_id]
      _ = ∑ a ∈ A, ∑ h : H, if h • a ∈ A then 1 else 0 := sum_comm
      _ = _ := by
        simp_rw [sum_boole, hcard]
        simp [pow_two, Nat.mul_assoc]
  have hhgood : good.Nonempty := card_pos.mp (hgood ▸ Nat.mul_pos (by omega) hk)
  obtain ⟨h, hh, hmin⟩ := exists_min_image good cost hhgood
  refine ⟨h, (mem_filter.mp hh).2, ?_⟩
  have hlower : good.card * cost h ≤ ∑ h' ∈ good, cost h' := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
      (sum_le_sum fun h' hh' => hmin h' hh' : (∑ _h' ∈ good, cost h) ≤ ∑ h' ∈ good, cost h')
  have hupper : ∑ h' ∈ good, cost h' ≤ ∑ h' : H, cost h' :=
    sum_le_sum_of_subset (subset_univ good)
  have hle := hlower.trans (hupper.trans_eq hsum)
  rw [hgood] at hle
  apply Nat.le_of_mul_le_mul_right _ hk
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hle

end Average


/-- In a doubly transitive permutation group omitting the alternating group,
every nonidentity element moves at least one tenth of the points. -/
theorem bochert_motion_of_two_pretransitive {X : Type*} [Fintype X] [DecidableEq X]
    (J : Subgroup (Perm X)) (h₂ : IsMultiplyPretransitive J X 2)
    (hAlt : ¬ alternatingGroup X ≤ J) (g₀ : J) (hg₀ : g₀ ≠ 1) :
    Fintype.card X ≤ 10 * g₀.val.support.card := by
  classical
  let : Fintype J := Fintype.ofFinite J
  have hprim := isPreprimitive_of_is_two_pretransitive h₂
  let candidates := univ.filter fun g : J => g ≠ 1
  have hg₀mem : g₀ ∈ candidates := mem_filter.mpr ⟨mem_univ _, hg₀⟩
  obtain ⟨g, hgmem, hmin⟩ := exists_min_image candidates (fun g => g.val.support.card) ⟨g₀, hg₀mem⟩
  let p : Perm X := g.val
  let S := p.support
  let m := S.card
  suffices hn : Fintype.card X ≤ 10 * m from hn.trans (Nat.mul_le_mul_left _ (hmin g₀ hg₀mem))
  have hgne : g ≠ 1 := (mem_filter.mp hgmem).2
  have hpne : p ≠ 1 := fun he => hgne (Subtype.ext he)
  have hm2 : 2 ≤ m := Perm.two_le_card_support_of_ne_one hpne
  have hmne2 : m ≠ 2 := by
    intro he
    have htop := Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim p
      (Perm.card_support_eq_two.mp he) g.property
    exact hAlt (htop ▸ le_top)
  have hmne3 : m ≠ 3 := fun he => hAlt
    (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim
      (card_support_eq_three_iff.mp he) g.property)
  have hm : 4 ≤ m := by omega
  by_cases hsmall : m < Fintype.card X
  swap
  · omega
  obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
  let H := stabilizer J x
  let Y := SubMulAction.ofStabilizer J x
  let : Fintype H := Fintype.ofFinite H
  let : Fintype Y := Fintype.ofFinite Y
  let : IsMultiplyPretransitive J X 2 := h₂
  let : IsPretransitive J X := isPretransitive_of_is_two_pretransitive
  let : IsPretransitive H Y := is_one_pretransitive_iff.mp
    ((SubMulAction.ofStabilizer.isMultiplyPretransitive (G := J) (n := 1) (a := x)).mp h₂)
  let A : Finset Y := S.subtype fun w => w ∈ SubMulAction.ofStabilizer J x
  let y : Y := ⟨p x, Perm.mem_support.mp hx⟩
  have hA : A.card = m - 1 := by
    rw [Finset.card_subtype]
    simp only [SubMulAction.mem_ofStabilizer_iff]
    have hfilter : S.filter (fun w => w ≠ x) = S.erase x := by
      ext w
      simp [and_comm]
    rw [hfilter, Finset.card_erase_of_mem hx]
  have hY : Fintype.card Y = Fintype.card X - 1 := by
    simpa only [Nat.card_eq_fintype_card] using SubMulAction.nat_card_ofStabilizer_eq J x
  obtain ⟨h, hout, hbound⟩ := bochert_exists_small_overlap (H := H) A y (by omega)
  let c : Perm X := h.val.val
  let q : Perm X := c * p * c⁻¹
  have hfix : c x = x := mem_stabilizer_iff.mp h.property
  have hfixinv : c⁻¹ x = x := by
    simpa using congrArg (fun w => (c⁻¹ : Perm X) w) hfix.symm
  have hqx : q x = c (p x) := by simp [q, Perm.mul_apply, hfixinv]
  have hqxout : q x ∉ S := by
    rw [hqx]
    exact fun hmem => hout (Finset.mem_subtype.mpr hmem)
  have hq : q.support = S.map c.toEmbedding := Perm.support_conj
  have hxq : x ∈ q.support := by
    rw [hq]
    exact Finset.mem_map.mpr ⟨x, hx, hfix⟩
  let B := A.filter fun a => h • a ∈ A
  let i : Y ↪ X := (Function.Embedding.subtype _).trans c.toEmbedding
  have hmap : B.map i = (S ∩ q.support).erase x := by
    ext z
    constructor
    · rintro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨haA, hhaA⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_erase.mpr ⟨(h • a).property, Finset.mem_inter.mpr
        ⟨Finset.mem_subtype.mp hhaA,
          hq.symm ▸ Finset.mem_map.mpr ⟨a.val, Finset.mem_subtype.mp haA, rfl⟩⟩⟩
    · intro hz
      obtain ⟨hzx, hzI⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzS, hzq⟩ := Finset.mem_inter.mp hzI
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hq ▸ hzq)
      have hax : a ≠ x := fun he => hzx (he ▸ hfix)
      let u : Y := ⟨a, hax⟩
      exact Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr
        ⟨Finset.mem_subtype.mpr ha, Finset.mem_subtype.mpr hzS⟩, rfl⟩
  have hcard : (S ∩ q.support).card = B.card + 1 := by
    have he := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx, hxq⟩)] at he
    have hpos : 0 < (S ∩ q.support).card := card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxq⟩⟩
    omega
  let qJ : J := h.val * g * h.val⁻¹
  let u : J := (g * qJ) * (qJ * g)⁻¹
  have hu : u ≠ 1 := fun he =>
    perm_commutator_ne_one_of_maps_support_outside p q hx hqxout (congrArg Subtype.val he)
  have hlow : m ≤ u.val.support.card := hmin u (mem_filter.mpr ⟨mem_univ _, hu⟩)
  have hupper : u.val.support.card ≤ 3 * (S ∩ q.support).card :=
    perm_commutator_support_card_le_three_inter p q
  have h₁ : m ≤ 3 * (B.card + 1) := hcard ▸ hlow.trans hupper
  have h₂' : B.card * (Fintype.card X - m) ≤ (m - 1) ^ 2 := by
    have he : Fintype.card Y - A.card = Fintype.card X - m := by omega
    rw [he, hA] at hbound
    exact hbound
  exact bochert_degree_le_ten_mul_of_coefficient hm h₁ h₂'

/-- The motion estimate in terms of the cardinality of the moved-point subtype. -/
theorem bochert_nat_card_motion_of_two_pretransitive {X : Type*} [Fintype X] [DecidableEq X]
    (J : Subgroup (Perm X)) (h₂ : IsMultiplyPretransitive J X 2)
    (hAlt : ¬ alternatingGroup X ≤ J) (g : J) (hg : g ≠ 1) :
    Nat.card X ≤ 10 * Nat.card {x : X // g • x ≠ x} := by
  classical
  let e : {x : X // g • x ≠ x} ≃ g.val.support :=
    Equiv.subtypeEquivRight fun _ => Perm.mem_support.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact bochert_motion_of_two_pretransitive J h₂ hAlt g hg

end Erdos1162

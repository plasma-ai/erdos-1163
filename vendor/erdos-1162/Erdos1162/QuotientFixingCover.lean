module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quotient comparators from fixing subgroups

If `M ⊴ U ≤ S_w` matches each element of `U` pointwise on `s`, `quotient_has_fixing_comparator`
covers `U ⧸ M` on `w-|s|` labels. Two labels can be removed when `w ≥ 2` and `M` is doubly
transitive, or when `U` is proper primitive and the `M`-orbit of an unordered pair is `U`-invariant.
For primitive `U` omitting `A_w` and transitive `M`, `quotient_has_small_suborbit_comparator`
removes a point and any set of at most three other points invariant under its stabilizer in `U`.
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- A normal subgroup that can match the given action on a set allows its
quotient to be covered by the faithful action of the fixing subgroup on
the complementary points. -/
theorem quotient_has_fixing_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (s : Set (Fin w))
    (hmatch : ∀ g : U, ∃ m : M, ∀ x ∈ s, m • x = g • x) :
    ∃ (C : Subgroup (Perm (Fin (w - s.ncard)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  let K := fixingSubgroup U s
  let X := SubMulAction.ofFixingSubgroup U s
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective (q.comp K.subtype) := by
    intro t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M t
    obtain ⟨m, hm⟩ := hmatch g
    have hmem : m.val⁻¹ * g ∈ K := by
      apply (mem_fixingSubgroup_iff U).2
      intro x hx
      rw [mul_smul, ← hm x hx]
      exact inv_smul_smul m.val x
    refine ⟨⟨m.val⁻¹ * g, hmem⟩, ?_⟩
    have hmq : q m.val = 1 := (QuotientGroup.eq_one_iff m.val).2 m.property
    change q (m.val⁻¹ * g) = q g
    rw [map_mul, map_inv, hmq, inv_one, one_mul]
  let f := MulAction.toPermHom K X
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ s
    · exact ((mem_fixingSubgroup_iff U).1 g.property x hx).trans
        (((mem_fixingSubgroup_iff U).1 h.property x hx).symm)
    · exact congrArg Subtype.val (Equiv.congr_fun he ⟨x, hx⟩)
  have hc : Nat.card X = w - s.ncard := by
    change Nat.card (sᶜ : Set (Fin w)) = w - s.ncard
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_fin]
  let e := Finite.equivFinOfCardEq hc
  let i := e.permCongrHom.toMonoidHom.comp f
  have hi : Function.Injective i := e.permCongrHom.injective.comp hf
  let E := MonoidHom.ofInjective hi
  exact ⟨i.range, (q.comp K.subtype).comp E.symm.toMonoidHom,
    hq.comp E.symm.surjective⟩

/-- A stable ordered-pair orbit for the normal subgroup yields a comparator
on two fewer points. -/
theorem quotient_has_pair_fixing_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    {x y : Fin w} (hxy : x ≠ y)
    (hpair : ∀ g : U, ∃ m : M, m • x = g • x ∧ m • y = g • y) :
    ∃ (C : Subgroup (Perm (Fin (w - 2)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  have h := quotient_has_fixing_comparator U M {x, y} (fun g => by
    obtain ⟨m, hm₁, hm₂⟩ := hpair g
    refine ⟨m, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact hm₁
    · exact (Set.mem_singleton_iff.1 hz) ▸ hm₂)
  rw [show ({x, y} : Set (Fin w)).ncard = 2 from Set.ncard_pair hxy] at h
  exact h

/-- In particular, a 2-transitive normal subgroup has a quotient comparator
on two fewer points. -/
theorem quotient_has_two_transitive_comparator {w : ℕ} (hw : 2 ≤ w)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hM : IsMultiplyPretransitive M (Fin w) 2) :
    ∃ (C : Subgroup (Perm (Fin (w - 2)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  let x : Fin w := ⟨0, by omega⟩
  let y : Fin w := ⟨1, by omega⟩
  have hxy : x ≠ y := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact quotient_has_pair_fixing_comparator U M hxy fun g =>
    is_two_pretransitive_iff.mp hM hxy (fun h => hxy (g.val.injective h))


private theorem quotient_has_complement_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (K : Subgroup U) (s : Set (Fin w))
    (hstable : ∀ g : K, (g.val : U) • s = s)
    (hq : Function.Surjective ((QuotientGroup.mk' M).comp K.subtype))
    (hkill : ∀ g : K, (∀ x ∉ s, (g.val : U) • x = x) → g.val ∈ M) :
    ∃ (C : Subgroup (Perm (Fin (w - s.ncard)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  let X : SubMulAction K (Fin w) :=
    { carrier := sᶜ
      smul_mem' := fun g x hx => by
        change (g.val : U) • x ∉ s
        intro he
        rw [← hstable g] at he
        obtain ⟨y, hy, hyx⟩ := Set.mem_smul_set.1 he
        exact hx (((MulAction.injective g.val) hyx) ▸ hy) }
  let q := QuotientGroup.mk' M
  let f := MulAction.toPermHom K X
  have hc : Nat.card X = w - s.ncard := by
    change Nat.card (sᶜ : Set (Fin w)) = w - s.ncard
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_fin]
  let e := Finite.equivFinOfCardEq hc
  let i := e.permCongrHom.toMonoidHom.comp f
  have hi : i.ker ≤ (q.comp K.subtype).ker := by
    intro g hg
    change i g = 1 at hg
    change q g.val = 1
    apply (QuotientGroup.eq_one_iff g.val).2
    apply hkill g
    intro x hx
    have hf : f g = 1 := e.permCongrHom.injective
      (hg.trans (map_one e.permCongrHom).symm)
    exact congrArg Subtype.val (Equiv.congr_fun hf ⟨x, hx⟩)
  let E := QuotientGroup.quotientKerEquivRange i
  let l := QuotientGroup.lift i.ker (q.comp K.subtype) hi
  have hl : Function.Surjective l := by
    intro t
    obtain ⟨g, rfl⟩ := hq t
    exact ⟨QuotientGroup.mk' i.ker g, QuotientGroup.lift_mk' i.ker hi g⟩
  exact ⟨i.range, l.comp E.symm.toMonoidHom, hl.comp E.symm.surjective⟩

/-- The setwise stabilizer also covers the quotient when all of its action
kernel on the complementary points already lies in the normal subgroup. -/
theorem quotient_has_setwise_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (s : Set (Fin w))
    (hmatch : ∀ g : U, ∃ m : M, (m.val : U) • s = g • s)
    (hkill : ∀ g : U, (∀ x ∉ s, g • x = x) → g ∈ M) :
    ∃ (C : Subgroup (Perm (Fin (w - s.ncard)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  let K := stabilizer U s
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective (q.comp K.subtype) := by
    intro t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M t
    obtain ⟨m, hm⟩ := hmatch g
    have hmem : m.val⁻¹ * g ∈ K := by
      change (m.val⁻¹ * g) • s = s
      rw [mul_smul, ← hm, inv_smul_smul]
    refine ⟨⟨m.val⁻¹ * g, hmem⟩, ?_⟩
    have hmq : q m.val = 1 := (QuotientGroup.eq_one_iff m.val).2 m.property
    change q (m.val⁻¹ * g) = q g
    rw [map_mul, map_inv, hmq, inv_one, one_mul]
  exact quotient_has_complement_comparator U M K s (fun g => g.property) hq
    (fun g => hkill g.val)

/-- A primitive subgroup other than the whole symmetric group has no
nonidentity element supported on two specified points. -/
private theorem mem_normal_of_fixes_pair_complement {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) (hP : IsPreprimitive U (Fin w))
    (hU : U ≠ ⊤) {x y : Fin w} (hxy : x ≠ y) (g : U)
    (hfix : ∀ z ∉ ({x, y} : Set (Fin w)), g • z = z) : g ∈ M := by
  classical
  by_cases hg : g = 1
  · exact hg.symm ▸ M.one_mem
  have hgone : g.val ≠ 1 := fun he => hg (Subtype.ext he)
  have hs : g.val.support ⊆ ({x, y} : Finset (Fin w)) := by
    intro z hz
    by_contra! hz'
    exact (Perm.mem_support.1 hz) (hfix z (by simpa using hz'))
  have hle : g.val.support.card ≤ 2 := by
    simpa [hxy] using Finset.card_le_card hs
  have hge : 2 ≤ g.val.support.card := Perm.two_le_card_support_of_ne_one hgone
  have hswap := Perm.card_support_eq_two.1 (le_antisymm hle hge)
  exact False.elim (hU (Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hP
    g.val hswap g.property))

/-- A stable unordered-pair orbit suffices in a proper primitive subgroup.
An element in the complementary action kernel would have to be a swap. -/
theorem quotient_has_unordered_pair_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hP : IsPreprimitive U (Fin w)) (hU : U ≠ ⊤)
    {x y : Fin w} (hxy : x ≠ y)
    (hpair : ∀ g : U, ∃ m : M, (m.val : U) • ({x, y} : Set (Fin w)) = g • {x, y}) :
    ∃ (C : Subgroup (Perm (Fin (w - 2)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  have h := quotient_has_setwise_comparator U M {x, y} hpair
    (mem_normal_of_fixes_pair_complement U M hP hU hxy)
  rw [show ({x, y} : Set (Fin w)).ncard = 2 from Set.ncard_pair hxy] at h
  exact h

/-- A small invariant set of the point stabilizer can be omitted from its
action on the other points. The complementary action kernel would consist
of permutations supported on at most three points. -/
theorem quotient_has_small_suborbit_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    [IsPretransitive M (Fin w)] (hP : IsPreprimitive U (Fin w))
    (hU : ¬ alternatingGroup (Fin w) ≤ U) (x : Fin w) (s : Set (Fin w))
    (hxs : x ∉ s) (hsmall : s.ncard ≤ 3)
    (hstable : ∀ g : stabilizer U x, (g.val : U) • s = s) :
    ∃ (C : Subgroup (Perm (Fin (w - (s.ncard + 1))))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  classical
  let K := stabilizer U x
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective (q.comp K.subtype) := by
    intro t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M t
    obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M x (g • x)
    change (m.val : U) • x = g • x at hm
    have hmem : m.val⁻¹ * g ∈ K := by
      change (m.val⁻¹ * g) • x = x
      rw [mul_smul, ← hm, inv_smul_smul]
    refine ⟨⟨m.val⁻¹ * g, hmem⟩, ?_⟩
    have hmq : q m.val = 1 := (QuotientGroup.eq_one_iff m.val).2 m.property
    change q (m.val⁻¹ * g) = q g
    rw [map_mul, map_inv, hmq, inv_one, one_mul]
  have hfix (g : K) : (g.val : U) • x = x := g.property
  have hg (g : K) : (g.val : U) • insert x s = insert x s := by
    rw [Set.smul_set_insert, hfix, hstable]
  have hkill (g : K) (h : ∀ y ∉ insert x s, (g.val : U) • y = y) : g.val ∈ M := by
    by_cases hgone : g.val.val = 1
    · rw [show g.val = 1 from Subtype.ext hgone]
      exact M.one_mem
    have hs : (g.val.val.support : Set (Fin w)) ⊆ s := by
      intro y hy
      by_contra! hy'
      apply Perm.mem_support.1 hy
      change (g.val : U) • y = y
      by_cases hyx : y = x
      · simpa only [hyx] using hfix g
      · exact h y (by simpa only [Set.mem_insert_iff, not_or] using And.intro hyx hy')
    have hle : g.val.val.support.card ≤ 3 := by
      simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard hs).trans hsmall
    have hge := Perm.two_le_card_support_of_ne_one hgone
    rcases (show g.val.val.support.card = 2 ∨ g.val.val.support.card = 3 by omega) with h₂ | h₃
    · have htop := Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hP g.val.val
        (Perm.card_support_eq_two.1 h₂) g.val.property
      exact False.elim (hU (htop ▸ le_top))
    · exact False.elim (hU (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hP
        (card_support_eq_three_iff.1 h₃) g.val.property))
  have h := quotient_has_complement_comparator U M K (insert x s) hg hq hkill
  rw [Set.ncard_insert_of_notMem hxs] at h
  exact h

end Erdos1162

/-- info: 'Erdos1162.quotient_has_two_transitive_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.quotient_has_two_transitive_comparator

/-- info: 'Erdos1162.quotient_has_unordered_pair_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.quotient_has_unordered_pair_comparator

/-- info: 'Erdos1162.quotient_has_small_suborbit_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.quotient_has_small_suborbit_comparator

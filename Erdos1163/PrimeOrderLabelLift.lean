module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Sylow

/-!
# Lifting prime cycles through equivariant labels

For an equivariant label map, an element of prime order `p` fixes every point in a fixed fibre of
size less than `p`, and if all fibres have size `b < p`, its fixed-point count is `b` times its
fixed-label count (`card_fixed_points_eq_mul_of_label_map`). Suppose `J ≤ Perm X` fixes `X \ U`
pointwise and an invariant subset `U` has equivariant labels `U → Y` with common fibre size `b < p`.
A `p`-cycle in the label image gives an order-`p` element of `J` moving exactly `p*b` points
(`exists_prime_order_support_mul_of_label_map`).
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

/-- A prime-order element fixes every point in a preserved fibre whose
size is smaller than the prime. -/
theorem smul_eq_self_of_fixed_label_of_card_lt {G X Y : Type*} [Group G] [Finite X]
    [MulAction G X] (f : G →* Perm Y) (label : X → Y)
    (hlabel : ∀ (g : G) (x : X), label (g • x) = f g (label x))
    {p : ℕ} {g : G} {x : X} (hp : p.Prime) (hsmall : Nat.card {z : X // label z = label x} < p)
    (hg : orderOf g = p)
    (hfix : f g (label x) = label x) : g • x = x := by
  let K := (stabilizer (Perm Y) (label x)).comap f
  let V : SubMulAction K X :=
    { carrier := {z | label z = label x}
      smul_mem' := by
        intro k z hz
        change label z = label x at hz
        change label (k.val • z) = label x
        rw [hlabel, hz]
        exact mem_stabilizer_iff.mp k.property }
  let k : K := ⟨g, mem_stabilizer_iff.mpr hfix⟩
  let ρ := toPermHom K V
  have ho : orderOf k = p := (Subgroup.orderOf_coe k).symm.trans hg
  have hdiv : orderOf (ρ k) ∣ p := ho ▸ orderOf_map_dvd ρ k
  have hρ : ρ k = 1 := by
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · exact orderOf_eq_one_iff.mp h
    · have hcard := orderOf_dvd_natCard (ρ k)
      rw [h, Nat.card_perm] at hcard
      exact False.elim (hsmall.not_ge (hp.dvd_factorial.mp hcard))
  let x' : V := ⟨x, rfl⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hρ x')

/-- When equal-sized fibres are smaller than the prime, the fixed points
of a prime-order element are exactly the fibres over its fixed labels. -/
theorem card_fixed_points_eq_mul_of_label_map {G X Y : Type*} [Group G] [Finite X] [Finite Y]
    [MulAction G X] (f : G →* Perm Y) (label : X → Y)
    (hlabel : ∀ (g : G) (x : X), label (g • x) = f g (label x))
    {b p : ℕ} (hfibre : ∀ y, Nat.card {x : X // label x = y} = b)
    (hp : p.Prime) (hb : b < p) {g : G} (hg : orderOf g = p) :
    Nat.card {x : X // g • x = x} = b * Nat.card {y : Y // f g y = y} := by
  classical
  let T := {y : Y // f g y = y}
  let _ : Fintype T := Fintype.ofFinite T
  have hfixed (x : X) : g • x = x ↔ f g (label x) = label x :=
    ⟨fun h => (hlabel g x).symm.trans (congrArg label h),
      smul_eq_self_of_fixed_label_of_card_lt f label hlabel hp ((hfibre (label x)).symm ▸ hb) hg⟩
  let e : (Σ y : T, {x : X // label x = y.val}) ≃ {x : X // g • x = x} :=
    { toFun := fun ⟨y, x⟩ => ⟨x.val, (hfixed x.val).mpr (x.property.symm ▸ y.property)⟩
      invFun := fun x => ⟨⟨label x.val, (hfixed x.val).mp x.property⟩, ⟨x.val, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨y, hy⟩, ⟨x, hxy⟩⟩
        change label x = y at hxy
        subst y
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e.symm, Nat.card_sigma]
  simp only [hfibre, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, T,
    Nat.card_eq_fintype_card, Nat.mul_comm]

/-- A prime cycle in a quotient action on equal-sized fibres lifts to a
prime-order permutation whose support consists of exactly the moved fibres,
provided each fibre is smaller than the prime. -/
theorem exists_prime_order_support_mul_of_label_map {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {J : Subgroup (Perm X)}
    (f : J →* Perm Y) (U : SubMulAction J X)
    (houtside : ∀ (g : J) {x : X}, x ∉ U → (g : Perm X) x = x)
    (label : U → Y) (hlabel : ∀ (g : J) (x : U), label (g • x) = f g (label x))
    {b p : ℕ} (hfibre : ∀ y, Nat.card {x : U // label x = y} = b)
    (hp : p.Prime) (hb : b < p) {σ : Perm Y} (hσ : σ.IsCycle)
    (horder : orderOf σ = p) (hmem : σ ∈ f.range) :
    ∃ g : J, orderOf g = p ∧ (g : Perm X).support.card = p * b := by
  classical
  obtain ⟨a, ha⟩ := hmem
  have hdvd : p ∣ Nat.card (Subgroup.zpowers a) := by
    rw [Nat.card_zpowers, ← horder, ← ha]
    exact orderOf_map_dvd f a
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let g : J := v.val
  have hg : orderOf g = p := (Subgroup.orderOf_coe v).trans hv
  have hne : g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hg
    exact hp.ne_one hg.symm
  have hfix {x : U} (hx : f g (label x) = label x) : g • x = x :=
    smul_eq_self_of_fixed_label_of_card_lt f label hlabel hp ((hfibre (label x)).symm ▸ hb) hg hx
  have hgne : f g ≠ 1 := by
    intro he
    apply hne
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ U
    · exact congrArg Subtype.val (hfix (x := ⟨x, hx⟩) (by rw [he, Perm.one_apply]))
    · exact houtside g hx
  have hfg : f g ∈ Subgroup.zpowers σ := by
    rw [← ha, ← MonoidHom.map_zpowers]
    exact ⟨g, v.property, rfl⟩
  obtain ⟨i, hi, hai⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hfg)
  have his : (f g).support = σ.support := by
    rw [← hai]
    refine hσ.support_pow_of_pos_of_lt_orderOf (Nat.pos_of_ne_zero ?_) (Finset.mem_range.mp hi)
    intro he
    exact hgne (hai.symm.trans (he ▸ pow_zero σ))
  have hc : (f g).support.card = p := his ▸ hσ.orderOf.symm.trans horder
  let S := (g : Perm X).support
  let T := (f g).support
  have hmove (x : U) : (x : X) ∈ S ↔ label x ∈ T := by
    simp only [S, T, Perm.mem_support]
    constructor
    · intro hx hy
      exact hx (congrArg Subtype.val (hfix hy))
    · intro hx hy
      have hxy : g • x = x := Subtype.ext hy
      apply hx
      exact (hlabel g x).symm.trans (congrArg label hxy)
  let e : (Σ y : T, {x : U // label x = (y : Y)}) ≃ S :=
    { toFun := fun ⟨y, x⟩ => ⟨x.val.val, (hmove x.val).mpr (x.property.symm ▸ y.property)⟩
      invFun := fun x =>
        let u : U := ⟨x.val, Classical.byContradiction
          (fun h => Perm.mem_support.mp x.property (houtside g h))⟩
        ⟨⟨label u, (hmove u).mp x.property⟩, ⟨u, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨y, hy⟩, ⟨x, hxy⟩⟩
        change label x = y at hxy
        subst y
        rfl
      right_inv := fun _ => rfl }
  refine ⟨g, hg, ?_⟩
  change S.card = p * b
  rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card, Nat.card_congr e.symm, Nat.card_sigma]
  simp only [hfibre, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Fintype.card_coe]
  rw [hc]

end Erdos1163

module

public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.JointCharacterBudget
public import Erdos1162.LargeOrbitRecurrence
import all Erdos1162.JointCharacterBudget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion of cyclic transitive orbits

A degree-`b` permutation group has at most `2^((8/15)b)` homomorphisms to any finite cyclic group
(`permutation_hom_to_cyclic_le`), including each quotient of a cyclic local group. For fixed cyclic
`U ≤ S_w` with `w ≥ 6`, the family ratio for marked local action `U` in degree `b+w` is eventually
bounded by a constant times `2^(-b/64)` times the unrestricted ratio in degree `b`. Cyclic
transitive orbits with widths `6 ≤ w < W` for fixed `W` satisfy the even-degree polynomial forward
bound (`bounded_cyclic_transitive_orbit_even_polynomial`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local instance finiteCyclicOrbitMonoidHom {A B : Type} [Monoid A] [Monoid B]
    [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- A cyclic quotient uses the permutation degree of the exterior group
through its abelianization. -/
theorem permutation_hom_to_cyclic_le {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (T : Type) [Group T] [Finite T] [IsCyclic T] :
    (Nat.card (J →* T) : ℝ) ≤ (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
  let : CommGroup T := IsCyclic.commGroup
  have hcount : Nat.card (J →* T) ≤ Nat.card (Abelianization J) :=
    (Nat.card_congr (Abelianization.lift : (J →* T) ≃ (Abelianization J →* T))).le.trans
      card_hom_to_cyclic_le
  apply natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le
  exact (Nat.pow_le_pow_left hcount 3).trans (by
    simpa only [Nat.card_fin] using card_abelianization_pow_three_le_three_pow (G := J) (Y := Fin b))

/-- A specified cyclic quotient axis can be priced without any coarse count
on the exterior group. -/
theorem cyclic_orbit_axis_maps_le {b w : ℕ} (J : Subgroup (Perm (Fin b)))
    {U : Subgroup (Perm (Fin w))} (N : Subgroup U) [N.Normal] [IsCyclic (U ⧸ N)] :
    (Nat.card {f : J →* U ⧸ N // Function.Surjective f} : ℝ) ≤
      (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
  have hcount : Nat.card {f : J →* U ⧸ N // Function.Surjective f} ≤
      Nat.card (J →* U ⧸ N) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact (by exact_mod_cast hcount : (Nat.card {f : J →* U ⧸ N // Function.Surjective f} : ℝ) ≤
    Nat.card (J →* U ⧸ N)).trans (permutation_hom_to_cyclic_le J (U ⧸ N))

/-- Sum the common cyclic character bound over the local normal subgroups. -/
theorem cyclic_orbit_quotient_maps_le {b w : ℕ} (J : Subgroup (Perm (Fin b)))
    (U : Subgroup (Perm (Fin w))) [IsCyclic U] :
    (Nat.card (OrbitQuotientMap J U) : ℝ) ≤
      Nat.card {N : Subgroup U // N.Normal} * (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
  classical
  let : Fintype {N : Subgroup U // N.Normal} := Fintype.ofFinite _
  rw [OrbitQuotientMap, Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : {N : Subgroup U // N.Normal}, (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
      apply Finset.sum_le_sum
      intro N _
      let : N.val.Normal := N.property
      let : IsCyclic (U ⧸ N.val) :=
        isCyclic_of_surjective (QuotientGroup.mk' N.val) (QuotientGroup.mk'_surjective N.val)
      exact cyclic_orbit_axis_maps_le J N.val
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- A fixed cyclic local action of degree at least six has exponential
saving over the exterior count. -/
theorem cyclic_local_action_recurrence {w : ℕ} (hw : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) [IsCyclic U] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  classical
  let D : ℝ := Nat.card {N : Subgroup U // N.Normal}
  have hwR : (3 : ℝ) ≤ (w / 2 : ℕ) := by
    exact_mod_cast (show 3 ≤ w / 2 by omega)
  obtain ⟨K,hK,hrow⟩ := strict_width_cold_budget w D (8 / 15)
    (by dsimp [D]; positivity) (by linarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [hrow] with b hb
  have hcount := card_subgroups_with_local_action_le_sum b w U
  have hreal : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U} : ℝ) ≤
      ((b+w).descFactorial w : ℝ) *
        ∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U) : ℝ) := by
    exact_mod_cast hcount
  have hexp : (2:ℝ)^(-((((w/2:ℕ):ℝ)/4-8/15)/2)*b) ≤
      (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  rw [subgroupFamilyRatio]
  calc
    _ ≤ (((b+w).descFactorial w : ℝ) *
        ∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U) : ℝ)) /
          subgroupCountBenchmark (b+w) :=
      div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le
    _ ≤ ((b+w).descFactorial w : ℝ) * (D * (2 : ℝ) ^ ((8/15 : ℝ)*b)) *
          Nat.card (Subgroup (Perm (Fin b))) / subgroupCountBenchmark (b+w) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ _ : Subgroup (Perm (Fin b)), D * (2 : ℝ) ^ ((8/15 : ℝ)*b) :=
          Finset.sum_le_sum (fun J _ => cyclic_orbit_quotient_maps_le J U)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
    _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

/-- A fixed cyclic local action gives each even-degree polynomial forward row. -/
theorem cyclic_local_action_even_polynomial {w : ℕ} (hw : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) [IsCyclic U] :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨K,hK,hrow⟩ := cyclic_local_action_recurrence hw U
  have hforward := forward_row_of_strict_quotient_recurrence (show 0 < w by omega) U hK hrow
  apply EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (c := 1/256) (by norm_num)
  filter_upwards [hforward] with n hn
  exact fun _ => hn

/-- A cyclic transitive action on a marked physical orbit of the given width. -/
abbrev HasCyclicTransitiveOrbit {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  HasTransitiveOrbitWith w (fun U => IsCyclic U) H

/-- Choose the physical chart of an actual orbit whose permutation image is cyclic. -/
theorem hasCyclicTransitiveOrbit_of_actual_orbit {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (hcyclic : IsCyclic (MulAction.toPermHom H (orbit H x)).range) :
    HasCyclicTransitiveOrbit (Nat.card (orbit H x)) H := by
  let e := Finite.equivFin (orbit H x)
  let f := MulAction.toPermHom H (orbit H x)
  let ρ := e.permCongrHom.toMonoidHom.comp f
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  have h (g : H) (i : Fin (Nat.card (orbit H x))) : g.val (u i) = u (ρ g i) := by
    change g.val (e.symm i).val = (e.symm (e (g • e.symm i))).val
    rw [e.symm_apply_apply]
    rfl
  have ht : IsPretransitive ρ.range (Fin (Nat.card (orbit H x))) := by
    constructor
    intro i j
    obtain ⟨g,hg⟩ := exists_smul_eq H (e.symm i) (e.symm j)
    refine ⟨ρ.rangeRestrict g,?_⟩
    change e (g • e.symm i) = j
    rw [hg,e.apply_symm_apply]
  let : IsCyclic f.range := hcyclic
  have hc : IsCyclic ρ.range := by
    rw [show ρ.range = f.range.map e.permCongrHom.toMonoidHom from MonoidHom.range_comp _ _]
    exact isCyclic_of_surjective (e.permCongrHom.toMonoidHom.subgroupMap f.range)
      (e.permCongrHom.toMonoidHom.subgroupMap_surjective f.range)
  refine ⟨ρ.range,⟨ht,hc⟩,u,?_,?_⟩
  · intro g hg
    let k : H := ⟨g,hg⟩
    exact ⟨ρ.rangeRestrict k,h k⟩
  · intro p
    obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective p
    exact ⟨g.val,g.property,h g⟩

private theorem even_family_polynomial_exists_finite {T : Type} [Finite T]
    (P : T → (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hP : ∀ t, EvenFamilyPolynomialForwardBound (P t)) :
    EvenFamilyPolynomialForwardBound (fun n H => ∃ t, P t n H) := by
  classical
  let : Fintype T := Fintype.ofFinite _
  intro k
  choose K hK hrow using fun t => hP t k
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  intro he
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ t, P t n H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  let mark (H : Src) : Σ t : T, Rows t := ⟨H.property.choose,H.val,H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t he)).trans_eq
  rw [← Finset.sum_mul, ← Finset.sum_div]

/-- Count all cyclic transitive local actions at a fixed degree at least six. -/
theorem cyclic_transitive_orbit_even_polynomial {w : ℕ} (hw : 6 ≤ w) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasCyclicTransitiveOrbit w H) := by
  let T := {U : Subgroup (Perm (Fin w)) // IsCyclic U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrows := even_family_polynomial_exists_finite P (fun t => by
    let : IsCyclic t.val := t.property
    exact cyclic_local_action_even_polynomial hw t.val)
  apply hrows.mono
  intro n _ H hH
  obtain ⟨U,⟨_,hc⟩,u,hu⟩ := hH
  exact ⟨⟨U,hc⟩,u,hu⟩

/-- A fixed cutoff admits a single even-degree polynomial forward row for
all cyclic transitive local actions of widths at least six below it. -/
theorem bounded_cyclic_transitive_orbit_even_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicTransitiveOrbit w H) := by
  let T := {w : Fin W // 6 ≤ w.val}
  have hrows := even_family_polynomial_exists_finite
    (fun t : T => fun _ H => HasCyclicTransitiveOrbit t.val.val H)
    (fun t => cyclic_transitive_orbit_even_polynomial t.property)
  apply hrows.mono
  intro n _ H hH
  obtain ⟨w,hw,hW,h⟩ := hH
  exact ⟨⟨⟨w,hW⟩,hw⟩,h⟩

end Erdos1162

/-- info: 'Erdos1162.hasCyclicTransitiveOrbit_of_actual_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.hasCyclicTransitiveOrbit_of_actual_orbit

/-- info: 'Erdos1162.bounded_cyclic_transitive_orbit_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_cyclic_transitive_orbit_even_polynomial

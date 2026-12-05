module

public import Erdos1162.OddComparatorFrontier
public import Erdos1162.OddComparatorInstances
public import Erdos1162.PrimitiveSixEven
import Erdos1162.MinimalNormalSubgroup
import all Erdos1162.OddComparatorFrontier
import all Erdos1162.PrimitiveSixEven
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.NumberTheory.Divisors

/-!
# Primitive actions on six points in odd degree

`hasTwoLabelComparator_of_primitive_six` gives every primitive `U ≤ S₆` a polynomial comparison
saving at least two labels. In the minimal normal subgroup argument, divisibility of its order by
five gives a four-label cover of the quotient, while divisibility by nine implies `A₆ ≤ U`. The
families inducing a fixed primitive six-label action and any such action have polynomial forward
bounds in odd ambient degree (`fixed_primitive_six_odd_polynomial`, `primitive_six_odd_polynomial`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private theorem part_odd_le_three {m : ℕ} (hm : m ∣ 720)
    (h₂ : ¬ 2 ∣ m) (h₅ : ¬ 5 ∣ m) (h₉ : ¬ 9 ∣ m) : m ≤ 3 := by
  have hsmall : ((720 : ℕ).divisors.filter (fun k => ¬ 2 ∣ k ∧ ¬ 5 ∣ k ∧ ¬ 9 ∣ k)) ⊆
      Finset.range 4 := by decide
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (hsmall (Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hm,by decide⟩,h₂,h₅,h₉⟩)))

private theorem solvable_of_card_dvd_720 {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ∣ 720) (h₅ : ¬ 5 ∣ Nat.card G) (h₉ : ¬ 9 ∣ Nat.card G) :
    Group.IsSolvable G := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  let K : Subgroup G := P
  let : Group.IsNilpotent K := P.isPGroup'.isNilpotent
  have hi : K.index ≤ 3 := part_odd_le_three (K.index_dvd_card.trans hG)
    P.not_dvd_index (fun h => h₅ (h.trans K.index_dvd_card))
    (fun h => h₉ (h.trans K.index_dvd_card))
  let f := MulAction.toPermHom G (G ⧸ K)
  let : Group.IsSolvable (Perm (G ⧸ K)) := Perm.isSolvable (by
    rw [← K.index_eq_card]
    omega)
  apply Group.isSolvable_of_ker_le_range K.subtype f
  change (MulAction.toPermHom G (G ⧸ K)).ker ≤ K.subtype.range
  rw [Subgroup.range_subtype, ← K.normalCore_eq_ker]
  exact K.normalCore_le

private theorem quotient_has_four_label_comparator_of_five_dvd
    (U : Subgroup (Perm (Fin 6))) (M : Subgroup U) [M.Normal]
    [IsPretransitive M (Fin 6)] (h₅ : 5 ∣ Nat.card M) :
    ∃ (C : Subgroup (Perm (Fin 4))) (p : C →* U ⧸ M), Function.Surjective p := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := M) 5 h₅
  let i := U.subtype.comp M.subtype
  let f := i a
  have hf : orderOf f = 5 :=
    (orderOf_injective i (U.subtype_injective.comp M.subtype_injective) a).trans ha
  have hc : f.IsCycle := Perm.isCycle_of_prime_order' (by rw [hf]; decide)
    (by rw [hf,Fintype.card_fin]; decide)
  have hs : f.support.card = 5 := hc.orderOf.symm.trans hf
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := f.support)
    (t := (Finset.univ : Finset (Fin 6))) (by rw [hs,Finset.card_univ,Fintype.card_fin]; decide)
  have hfix : f x = x := Perm.notMem_support.mp hx
  have hsupport : f.support = Finset.univ.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hz),Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Fintype.card_fin,hs]
  have hmov (z : Fin 6) (hz : z ≠ x) : f z ≠ z := by
    apply Perm.mem_support.mp
    rw [hsupport]
    exact Finset.mem_erase.mpr ⟨hz,Finset.mem_univ z⟩
  obtain ⟨y,hy⟩ := exists_ne x
  apply quotient_has_pair_fixing_comparator U M hy.symm
  intro g
  obtain ⟨m,hm⟩ := exists_smul_eq M x (g • x)
  let z := m⁻¹ • (g • y)
  have hz : z ≠ x := by
    intro h
    apply hy
    apply g.val.injective
    change g • y = g • x
    rw [← hm, ← h]
    exact (smul_inv_smul m (g • y)).symm
  obtain ⟨k,hk⟩ := hc.exists_pow_eq (hmov y hy) (hmov z hz)
  have hka (v : Fin 6) : (a^k) • v = (f^k) v := by
    change i (a^k) v = _
    rw [map_pow]
  refine ⟨m*a^k,?_,?_⟩
  · rw [mul_smul,hka,Perm.pow_apply_eq_self_of_apply_eq_self hfix,hm]
  · rw [mul_smul,hka,hk]
    exact smul_inv_smul m (g • y)

private theorem alternating_le_of_nine_dvd
    (U : Subgroup (Perm (Fin 6))) (hU : IsPreprimitive U (Fin 6))
    (M : Subgroup U) [IsPretransitive M (Fin 6)] (h₉ : 9 ∣ Nat.card M) :
    alternatingGroup (Fin 6) ≤ U := by
  classical
  let x : Fin 6 := 0
  let K := stabilizer M x
  have hk : K.index * Nat.card K = Nat.card M := K.index_mul_card
  change (stabilizer M x).index * Nat.card K = Nat.card M at hk
  rw [index_stabilizer_of_transitive M x,Nat.card_fin] at hk
  have h₃ : 3 ∣ Nat.card K := by rw [← hk] at h₉; omega
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 h₃
  let i := U.subtype.comp (M.subtype.comp K.subtype)
  let f := i a
  have hf : orderOf f = 3 := (orderOf_injective i
    (U.subtype_injective.comp (M.subtype_injective.comp K.subtype_injective)) a).trans ha
  have hfix : f x = x := a.property
  have hlt : f.support.card < 6 := by
    have hsub : f.support ⊂ (Finset.univ : Finset (Fin 6)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun he => by
        apply Perm.notMem_support.mpr hfix
        rw [he]
        exact Finset.mem_univ x⟩
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_lt_card hsub
  have hc : f.IsCycle := Perm.isCycle_of_prime_order (by rw [hf]; decide)
    (by rwa [hf])
  have hthree : f.IsThreeCycle := card_support_eq_three_iff.mp (hc.orderOf.symm.trans hf)
  exact Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hU hthree a.val.val.property

/-- Every primitive action on six labels has a polynomial comparison saving
two labels. The minimal normal subgroup supplies a five-cycle or forces
the natural alternating action. -/
theorem hasTwoLabelComparator_of_primitive_six (U : Subgroup (Perm (Fin 6)))
    (hU : IsPreprimitive U (Fin 6)) : HasTwoLabelComparator U := by
  classical
  let : IsPreprimitive U (Fin 6) := hU
  let : Nontrivial U := by
    obtain ⟨g,hg⟩ := exists_smul_eq U (0 : Fin 6) 1
    exact ⟨⟨g,1,fun h => (by decide : (0 : Fin 6) ≠ 1) (by simpa only [h,one_smul] using hg)⟩⟩
  let S : Set (Subgroup U) := {N | N.Normal ∧ N ≠ ⊥}
  obtain ⟨M,hM,hminimal⟩ := S.toFinite.exists_minimal
    (show S.Nonempty from ⟨⊤,inferInstance,top_ne_bot⟩)
  let : M.Normal := hM.1
  have hmin (K : Subgroup U) (hK : K.Normal) (hKM : K ≤ M) : K = ⊥ ∨ K = M := by
    by_cases h : K = ⊥
    · exact Or.inl h
    · exact Or.inr (le_antisymm hKM (hminimal ⟨hK,h⟩ hKM))
  have hnc := primitive_six_minimal_normal_not_commutative U hU M hM.2 hmin
  let : IsPretransitive M (Fin 6) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  by_cases h₅ : 5 ∣ Nat.card M
  · obtain ⟨C,p,hp⟩ := quotient_has_four_label_comparator_of_five_dvd U M h₅
    obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
    exact hasTwoLabelComparator_of_semisimple (by decide) U M D C p hp
  by_cases h₉ : 9 ∣ Nat.card M
  · exact hasTwoLabelComparator_of_alternating (by decide) U (alternating_le_of_nine_dvd U hU M h₉)
  have hcard : Nat.card M ∣ 720 := by
    have hc : Nat.card M ∣ Nat.card (Perm (Fin 6)) :=
      Nat.dvd_trans M.card_subgroup_dvd_card U.card_subgroup_dvd_card
    rwa [Nat.card_perm,Nat.card_fin,show (6 : ℕ).factorial = 720 by decide] at hc
  let : Nontrivial M := not_subsingleton_iff_nontrivial.mp fun h => by
    let : Subsingleton M := h
    exact hnc ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  let : Group.IsPerfect M := isPerfect_of_minimal M hnc hmin
  exact (Group.IsPerfect.not_isSolvable M (solvable_of_card_dvd_720 hcard h₅ h₉)).elim

/-- A fixed primitive action on six marked labels has a polynomial forward
bound in odd ambient degree. -/
theorem fixed_primitive_six_odd_polynomial (U : Subgroup (Perm (Fin 6)))
    (hU : IsPreprimitive U (Fin 6)) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨v,hv,C,D,d,h⟩ := hasTwoLabelComparator_of_primitive_six U hU
  exact odd_short_comparator_polynomial hv U C h

/-- All primitive six-label actions have a polynomial forward bound in odd
ambient degree. -/
theorem primitive_six_odd_polynomial :
    OddFamilyPolynomialForwardBound (fun _ H => HasPrimitiveSixAction H) := by
  apply (odd_bounded_two_label_comparator_polynomial 7).mono
  rintro n _ H ⟨U,hU,u,hu⟩
  unfold HasBoundedTwoLabelComparator
  exact ⟨⟨6,by decide⟩,U,hasTwoLabelComparator_of_primitive_six U hU,u,hu⟩

/-- info: 'Erdos1162.hasTwoLabelComparator_of_primitive_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasTwoLabelComparator_of_primitive_six

/-- info: 'Erdos1162.fixed_primitive_six_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_primitive_six_odd_polynomial

/-- info: 'Erdos1162.primitive_six_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_six_odd_polynomial

end Erdos1162

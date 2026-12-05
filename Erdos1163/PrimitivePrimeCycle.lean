module

public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Jordan's prime-cycle theorem

A primitive permutation group containing a cycle of prime length `p` that fixes
at least three points contains the alternating group
(`alternatingGroup_le_of_prime_cycle`). The cases `p = 2` and `p = 3` are
immediate. For larger `p`, Frattini's argument lifts permutations of the fixed
points to the normalizer of the cycle, and a power of the commutator of two
lifts is a three-cycle.
-/

@[expose] public section

namespace Erdos1163

open Equiv Equiv.Perm MulAction Subgroup
open scoped Pointwise commutatorElement

private theorem surjective_stabilizer_toPerm {G X : Type*} [Group G] [MulAction G X]
    [Finite X] (s : Set X) [IsMultiplyPretransitive G X (Nat.card s)] :
    Function.Surjective (toPermHom (stabilizer G s) s) := by
  intro σ
  let e := (Finite.equivFin s).symm
  let v : s ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  let f := e.toEmbedding.trans v
  let f' := (e.toEmbedding.trans σ.toEmbedding).trans v
  obtain ⟨g, hg⟩ := exists_smul_eq G f f'
  have h (x : s) : g • (x : X) = (σ x : X) := by
    have he := congrArg (fun u : Fin (Nat.card s) ↪ X => u (e.symm x)) hg
    simp only [Function.Embedding.smul_apply, f, f', v, Function.Embedding.coe_trans,
      Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at he
    exact he
  have hg' : g ∈ stabilizer G s := by
    apply (mem_stabilizer_set_iff_smul_set_subset s.toFinite).mpr
    rintro _ ⟨x, hx, rfl⟩
    change g • x ∈ s
    rw [h ⟨x, hx⟩]
    exact (σ ⟨x, hx⟩).property
  refine ⟨⟨g, hg'⟩, ?_⟩
  ext x
  exact h x

private theorem card_stabilizer_ker_dvd {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] [FaithfulSMul G X] (s : Set X) :
    Nat.card (toPermHom (stabilizer G s) s).ker ∣ (Nat.card (sᶜ : Set X)).factorial := by
  let M := stabilizer G s
  let f := toPermHom M s
  let i : M →* stabilizer G sᶜ := Subgroup.inclusion (stabilizer_compl (G := G) (s := s)).ge
  let g := (toPermHom (stabilizer G sᶜ) (sᶜ : Set X)).comp (i.comp f.ker.subtype)
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := X)
    intro x
    by_cases hx : x ∈ s
    · have ha := congrArg (fun σ : Perm s => (σ ⟨x, hx⟩ : X)) (MonoidHom.mem_ker.mp a.property)
      have hb := congrArg (fun σ : Perm s => (σ ⟨x, hx⟩ : X)) (MonoidHom.mem_ker.mp b.property)
      exact ha.trans hb.symm
    · exact congrArg (fun σ : Perm (sᶜ : Set X) => (σ ⟨x, hx⟩ : X)) hab
  rw [Nat.card_congr (MonoidHom.ofInjective hg).toEquiv, ← Nat.card_perm]
  exact g.range.card_subgroup_dvd_card

private theorem prime_cycle_in_stabilizer {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} {x : Perm X} (hx : x ∈ G) :
    (⟨x, hx⟩ : G) ∈ fixingSubgroup G ((x.support : Set X)ᶜ) := by
  intro a
  exact notMem_support.mp (by simpa only [Set.mem_compl_iff, Finset.mem_coe] using a.property)

/-- A primitive permutation group with a prime-length cycle fixing at least
three points contains the alternating group. -/
theorem alternatingGroup_le_of_prime_cycle {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (hG : IsPreprimitive G X) {x : Perm X} (hx : x ∈ G)
    (hcycle : x.IsCycle) (hp : (orderOf x).Prime) (hfix : orderOf x + 3 ≤ Nat.card X) :
    alternatingGroup X ≤ G := by
  classical
  let p := orderOf x
  change p.Prime at hp
  by_cases hp₂ : p = 2
  · have hswap : x.IsSwap := card_support_eq_two.mp (hcycle.orderOf.symm.trans hp₂)
    rw [subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG x hswap hx]
    exact le_top
  by_cases hp₃ : p = 3
  · apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hx
    exact card_support_eq_three_iff.mp (hcycle.orderOf.symm.trans hp₃)
  have hp4 : 4 ≤ p := by have := hp.two_le; omega
  let s : Set X := (x.support : Set X)ᶜ
  have hs_compl : Nat.card (sᶜ : Set X) = p := by
    simp only [s, compl_compl, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hcycle.orderOf.symm
  have hs : Nat.card s + p = Nat.card X := by
    rw [← hs_compl, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
  have hs3 : 3 ≤ Nat.card s := by change p + 3 ≤ Nat.card X at hfix; omega
  have hlocal : IsPreprimitive (fixingSubgroup G s) (SubMulAction.ofFixingSubgroup G s) := by
    let _ := isPretransitive_of_isCycle_mem hcycle hx
    apply IsPreprimitive.of_prime_card
    change (Nat.card (sᶜ : Set X)).Prime
    rwa [hs_compl]
  have hmultiple : IsMultiplyPreprimitive G X (Nat.card s + 1) := by
    have h := hG.isMultiplyPreprimitive (s := s) (n := Nat.card s - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.card s)] at h
    have he : Nat.card s - 1 + 2 = Nat.card s + 1 := by omega
    rw [he] at h
    exact h (Nat.card_coe_set_eq s).symm (by omega) hlocal
  let _ : IsMultiplyPretransitive G X (Nat.card s + 1) := hmultiple.isMultiplyPretransitive
  let _ : IsMultiplyPretransitive G X (Nat.card s) :=
    isMultiplyPretransitive_of_le (n := Nat.card s + 1) (by omega) (by omega)

  let M := stabilizer G s
  let f := toPermHom M s
  let K := f.ker
  have hgfix := prime_cycle_in_stabilizer hx
  let xM : M := ⟨⟨x, hx⟩, fixingSubgroup_le_stabilizer G s hgfix⟩
  let xK : K := ⟨xM, MonoidHom.mem_ker.mpr (by
    ext a
    exact (mem_fixingSubgroup_iff G).mp hgfix _ a.property)⟩
  have hc := card_stabilizer_ker_dvd (G := G) s
  rw [hs_compl] at hc
  have hxK : orderOf xK = p := by simp [xK, xM, p, K, M, f, Subgroup.orderOf_mk]
  let P₀ := zpowers xK
  have hP₀ : Nat.card P₀ = p := (Nat.card_zpowers xK).trans hxK
  let _ : Fact p.Prime := ⟨hp⟩
  have hidx : ¬ p ∣ P₀.index := by
    intro h
    have hd : p * p ∣ Nat.card K := by
      rw [← P₀.index_mul_card, hP₀]
      exact Nat.mul_dvd_mul_right h p
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hd' := hd.trans hc
    rw [hm, Nat.factorial_succ, Nat.mul_dvd_mul_iff_left (by omega : 0 < m + 1)] at hd'
    have hp' := hp.dvd_factorial.mp (hm.symm ▸ hd')
    omega
  let P := (IsPGroup.of_card (p := p) (n := 1) (by simpa using hP₀)).toSylow hidx
  let Q : Subgroup M := (P : Subgroup K).map K.subtype
  let N := normalizer (Q : Set M)
  have hsup : N ⊔ K = ⊤ := P.normalizer_sup_eq_top
  have hsurj : Function.Surjective (f.comp N.subtype) := by
    intro σ
    obtain ⟨y, hy⟩ := surjective_stabilizer_toPerm (G := G) s σ
    have hy' : y ∈ N ⊔ K := hsup.symm ▸ Subgroup.mem_top y
    obtain ⟨n, hn, k, hk, rfl⟩ := mem_sup_of_normal_right.mp hy'
    refine ⟨⟨n, hn⟩, ?_⟩
    change f n = σ
    change f (n * k) = σ at hy
    simpa only [f.map_mul, MonoidHom.mem_ker.mp hk, mul_one] using hy
  have hQ : Nat.card Q = p := by
    rw [Nat.card_congr ((P : Subgroup K).equivMapOfInjective K.subtype K.subtype_injective).toEquiv.symm]
    exact hP₀
  let _ : IsCyclic Q := isCyclic_of_prime_card hQ
  let eAut := IsCyclic.mulAutMulEquiv Q
  let _ : CommGroup (MulAut Q) := eAut.toMonoidHom.commGroupOfInjective eAut.injective
  have hgen : xM ∈ Q := by
    exact ⟨xK, mem_zpowers xK, rfl⟩

  let e := (Finite.equivFin s).symm
  let a := e ⟨0, by omega⟩
  let b := e ⟨1, by omega⟩
  let c := e ⟨2, by omega⟩
  have hab : a ≠ b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (e.injective h))
  have hac : a ≠ c := fun h => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val (e.injective h))
  have hbc : b ≠ c := fun h => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val (e.injective h))
  obtain ⟨u, hu⟩ := hsurj (swap a b)
  obtain ⟨v, hv⟩ := hsurj (swap a c)
  let z : N := ⁅u, v⁆
  have hz : z ∈ Q.normalizerMonoidHom.ker := by
    simp [z, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute,
      Commute.all]
  rw [Subgroup.normalizerMonoidHom_ker] at hz
  have hcomm := Subgroup.mem_centralizer_iff.mp hz xM hgen
  let fX : N →* Perm X := G.subtype.comp (M.subtype.comp N.subtype)
  have hcommX : Commute (fX z) x := by
    exact congrArg (fun m : M => m.val.val) hcomm.symm
  have hfixX (y : X) (hy : y ∉ s) : (fX z ^ p) y = y := by
    obtain ⟨hsup, hmem⟩ := hcycle.commute_iff.mp hcommX
    have hpow : (ofSubtype ((fX z).subtypePerm hsup)) ^ p = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers hmem)
    have hy' : y ∈ x.support := by simpa [s] using hy
    have hval := congrArg (fun σ : Perm X => σ y) hpow
    rw [← map_pow, ofSubtype_apply_of_mem _ hy'] at hval
    simpa only [subtypePerm_pow, subtypePerm_apply, one_apply] using hval

  let σ : Perm X := swap (a : X) (b : X) * swap (a : X) (c : X)
  have hσ : σ.IsThreeCycle := isThreeCycle_swap_mul_swap_same
    (Subtype.coe_injective.ne hab) (Subtype.coe_injective.ne hac) (Subtype.coe_injective.ne hbc)
  have hσ₂ : (σ ^ 2).IsThreeCycle := by simpa only [pow_two] using hσ.isThreeCycle_sq
  have hσp : ((σ ^ 2) ^ p).IsThreeCycle := by
    rw [← card_support_eq_three_iff, support_pow_coprime, hσ₂.card_support]
    rw [hσ₂.orderOf]
    exact (Nat.coprime_primes hp Nat.prime_three).mpr hp₃
  have hEq : fX (z ^ p) = (σ ^ 2) ^ p := by
    ext y
    by_cases hy : y ∈ s
    · have hmap : (f.comp N.subtype) z = (swap a b * swap a c) ^ 2 := by
        change (f.comp N.subtype) ⁅u, v⁆ = _
        rw [map_commutatorElement, hu, hv]
        simp only [commutatorElement_def, swap_inv, pow_two, mul_assoc]
      have hval := congrArg (fun w : Perm s => (w ⟨y, hy⟩ : X))
        ((map_pow (f.comp N.subtype) z p).trans (congrArg (fun w : Perm s => w ^ p) hmap))
      have he : ofSubtype (((swap a b * swap a c) ^ 2) ^ p) = (σ ^ 2) ^ p := by
        simp only [map_pow, map_mul, ofSubtype_swap_eq, σ]
      rw [← he, ofSubtype_apply_of_mem _ hy]
      exact hval
    · rw [map_pow, hfixX y hy]
      have ha : y ≠ a := fun h => hy (h.symm ▸ a.property)
      have hb : y ≠ b := fun h => hy (h.symm ▸ b.property)
      have hc : y ≠ c := fun h => hy (h.symm ▸ c.property)
      have hσy : σ y = y := by simp [σ, swap_apply_of_ne_of_ne, ha, hb, hc]
      exact (pow_apply_eq_self_of_apply_eq_self (pow_apply_eq_self_of_apply_eq_self hσy 2) p).symm
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG hσp
  rw [← hEq]
  exact (z ^ p).val.val.property

/-- A prime larger than half the degree can divide the order of a primitive
group omitting the alternating group only within two of the degree. -/
theorem primitive_prime_divisor_near_degree_of_half_lt {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (hG : IsPreprimitive G X) (hAlt : ¬ alternatingGroup X ≤ G)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) (hhalf : Nat.card X < 2 * p) :
    p ≤ Nat.card X ∧ Nat.card X ≤ p + 2 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have ho : orderOf (g : Perm X) = p := (Subgroup.orderOf_coe g).trans hg
  have hs : (g : Perm X).support.card ≤ Nat.card X := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hc := isCycle_of_prime_order (show (orderOf (g : Perm X)).Prime by rwa [ho])
    (show (g : Perm X).support.card < 2 * orderOf (g : Perm X) by rw [ho]; exact hs.trans_lt hhalf)
  refine ⟨(ho.symm.trans hc.orderOf).trans_le hs, ?_⟩
  by_contra! h
  exact hAlt (alternatingGroup_le_of_prime_cycle hG g.property hc (ho.symm ▸ hp) (by rw [ho]; omega))

end Erdos1163

/-- info: 'Erdos1163.alternatingGroup_le_of_prime_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.alternatingGroup_le_of_prime_cycle

/-- info: 'Erdos1163.primitive_prime_divisor_near_degree_of_half_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.primitive_prime_divisor_near_degree_of_half_lt

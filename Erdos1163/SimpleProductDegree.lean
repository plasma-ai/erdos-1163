module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Index
import Erdos1163.CoordinateOrderFactors
import Mathlib.Data.Fin.Rev

/-!
# Faithful degrees of direct powers of simple groups

In a faithful transitive action of a direct power of a nontrivial finite perfect
group, each point stabilizer has trivial normal core. If both coordinate
filtrations of a stabilizer, taken in opposite orders, had a full factor at the
same coordinate, commutators of lifts would put that coordinate subgroup inside
the normal core.
-/

@[expose] public section

namespace Erdos1163

open Erdos1162
open scoped commutatorElement

private def reverseCoordinates (r : ℕ) (T : Type*) [Group T] :
    (Fin r → T) ≃* (Fin r → T) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_mul' _ _ := rfl

private theorem index_eq_prod_diagonal_index {r : ℕ} {T : Type} [Group T] [Finite T]
    (H : Subgroup (Fin r → T)) :
    H.index = ∏ i, (leadingImage H i).index := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
  rw [H.card_mul_index, card_eq_prod_diagonal (fun _ => T) H, ← Finset.prod_mul_distrib,
    Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => ((leadingImage H i).card_mul_index).symm

private theorem axis_le_of_diagonals_eq_top {r : ℕ} {T : Type} [Group T]
    [Group.IsPerfect T] (H : Subgroup (Fin r → T)) (i : Fin r)
    (hforward : leadingImage H i = ⊤)
    (hbackward : leadingImage (H.map (reverseCoordinates r T).toMonoidHom) i.rev = ⊤) :
    ∀ t : T, (Pi.mulSingle i t : Fin r → T) ∈ H := by
  classical
  let e := reverseCoordinates r T
  let axis := MonoidHom.mulSingle (fun _ : Fin r => T) i
  change ∀ t : T, t ∈ H.comap axis
  suffices h : commutator T ≤ H.comap axis by
    rw [Group.IsPerfect.commutator_eq_top] at h
    exact fun t => h (Subgroup.mem_top t)
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  have ha : a ∈ leadingImage H i := hforward ▸ Subgroup.mem_top a
  have hb : b ∈ leadingImage (H.map e.toMonoidHom) i.rev :=
    hbackward ▸ Subgroup.mem_top b
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  obtain ⟨z, hz, hzy⟩ := y.property
  have hzy' (j : Fin r) : z j.rev = y.val j := congrFun hzy j
  have hxa' : x.val i = a := hxa
  have hzb : z i = b := by
    change y.val i.rev = b at hyb
    rwa [← hzy' i.rev, Fin.rev_rev] at hyb
  have hcomm : (Pi.mulSingle i ⁅a, b⁆ : Fin r → T) = ⁅x.val, z⁆ := by
    funext j
    change (Pi.mulSingle i ⁅a, b⁆ : Fin r → T) j = ⁅x.val j, z j⁆
    rcases lt_trichotomy j i with hj | rfl | hj
    · have hy' := mem_supportFiltration.mp hy j.rev (Fin.rev_lt_rev.mpr hj)
      have hz' : z j = 1 := by
        rwa [← hzy' j.rev, Fin.rev_rev] at hy'
      simp [Pi.mulSingle_eq_of_ne hj.ne, hz']
    · simp [hxa', hzb]
    · have hx' := mem_supportFiltration.mp hx j hj
      simp [Pi.mulSingle_eq_of_ne hj.ne', hx']
  change (Pi.mulSingle i ⁅a, b⁆ : Fin r → T) ∈ H
  rw [hcomm, commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem x.property hz) (H.inv_mem x.property)) (H.inv_mem hz)

private theorem axis_not_le_of_core_free {r : ℕ} {T : Type*} [Group T] [Nontrivial T]
    (H : Subgroup (Fin r → T)) (hcore : H.normalCore = ⊥) (i : Fin r) :
    ¬ ∀ t : T, (Pi.mulSingle i t : Fin r → T) ∈ H := by
  classical
  intro haxis
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have h : (Pi.mulSingle i t : Fin r → T) ∈ H.normalCore := by
    intro g
    convert haxis (g i * t * (g i)⁻¹) using 1
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  rw [hcore, Subgroup.mem_bot] at h
  exact ht (by simpa only [Pi.mulSingle_eq_same, Pi.one_apply] using congrFun h i)

private theorem exists_power_le_index_of_core_free_perfect_product {r m : ℕ} {T : Type}
    [Group T] [Finite T] [Nontrivial T] [Group.IsPerfect T] (H : Subgroup (Fin r → T))
    (hcore : H.normalCore = ⊥) (hindex : ∀ J : Subgroup T, J ≠ ⊤ → m ≤ J.index) :
    ∃ k, r ≤ 2 * k ∧ m ^ k ≤ H.index := by
  classical
  let e := reverseCoordinates r T
  let A (i : Fin r) := leadingImage H i
  let B (i : Fin r) := leadingImage (H.map e.toMonoidHom) i.rev
  have hB : (∏ i, (B i).index) = H.index := by
    calc
      (∏ i, (B i).index) = ∏ i, (leadingImage (H.map e.toMonoidHom) i).index :=
        Equiv.prod_comp Fin.revPerm (fun i => (leadingImage (H.map e.toMonoidHom) i).index)
      _ = H.index := by
        rw [← index_eq_prod_diagonal_index]
        exact H.index_map_equiv e
  let proper (P : Fin r → Subgroup T) := Finset.univ.filter fun i => P i ≠ ⊤
  have hcover : Finset.univ ⊆ proper A ∪ proper B := by
    intro i _
    by_cases ha : A i = ⊤
    · have hb : B i ≠ ⊤ := fun hb =>
        axis_not_le_of_core_free H hcore i (axis_le_of_diagonals_eq_top H i ha hb)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩)
  have hcount : r ≤ (proper A).card + (proper B).card := by
    have h := (Finset.card_le_card hcover).trans (Finset.card_union_le (proper A) (proper B))
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hpow (P : Fin r → Subgroup T) : m ^ (proper P).card ≤ ∏ i, (P i).index := by
    calc
      _ = ∏ _i ∈ proper P, m := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ proper P, (P i).index := Finset.prod_le_prod fun i hi =>
        hindex (P i) (Finset.mem_filter.mp hi).2
      _ ≤ ∏ i, (P i).index := Finset.prod_le_prod_of_subset_of_one_le
        (Finset.subset_univ _) fun i _ _ => Nat.pos_of_ne_zero (P i).index_ne_zero_of_finite
  rcases le_total (proper A).card (proper B).card with hab | hba
  · exact ⟨(proper B).card, by omega, (hpow B).trans_eq hB⟩
  · exact ⟨(proper A).card, by omega, (hpow A).trans_eq (index_eq_prod_diagonal_index H).symm⟩

private theorem pow_le_sq_of_power_bound {r m d : ℕ} (hd : 0 < d)
    (h : ∃ k, r ≤ 2 * k ∧ m ^ k ≤ d) : m ^ r ≤ d ^ 2 := by
  obtain ⟨k, hk, hpow⟩ := h
  by_cases hm : m = 0
  · subst m
    by_cases hr : r = 0
    · have hd' : 1 ≤ d := hd
      simpa only [hr, pow_zero, one_pow] using Nat.pow_le_pow_left hd' 2
    · simp [Nat.zero_pow (Nat.pos_of_ne_zero hr)]
  calc
    m ^ r ≤ m ^ (2 * k) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) hk
    _ = (m ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    _ ≤ d ^ 2 := Nat.pow_le_pow_left hpow 2

/-- An index bound for a core-free subgroup of a direct power of a
nontrivial perfect group. -/
theorem pow_le_sq_index_of_core_free_perfect_product {r m : ℕ} {T : Type}
    [Group T] [Finite T] [Nontrivial T] [Group.IsPerfect T] (H : Subgroup (Fin r → T))
    (hcore : H.normalCore = ⊥) (hindex : ∀ J : Subgroup T, J ≠ ⊤ → m ≤ J.index) :
    m ^ r ≤ H.index ^ 2 :=
  pow_le_sq_of_power_bound (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
    (exists_power_le_index_of_core_free_perfect_product H hcore hindex)

private theorem stabilizer_normalCore_eq_bot {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [FaithfulSMul G X] (x : X) :
    (MulAction.stabilizer G x).normalCore = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  have hg : (g⁻¹ * a * g) • x = x := MulAction.mem_stabilizer_iff.mp
    (by simpa only [inv_inv] using ha g⁻¹)
  simpa only [mul_smul, smul_inv_smul, one_smul] using congrArg (g • ·) hg

/-- In a faithful transitive action of a direct power of a nontrivial perfect
group, at least half the factors contribute an index to the degree. -/
theorem exists_power_le_degree_of_perfect_product {r m : ℕ} {G T : Type} {X : Type*}
    [Group G] [Group T] [Finite T] [Nontrivial T] [Group.IsPerfect T]
    [MulAction G X] [MulAction.IsPretransitive G X] [FaithfulSMul G X] (x : X)
    (e : G ≃* (Fin r → T)) (hindex : ∀ J : Subgroup T, J ≠ ⊤ → m ≤ J.index) :
    ∃ k, r ≤ 2 * k ∧ m ^ k ≤ Nat.card X := by
  let K := MulAction.stabilizer G x
  let H := K.map e.toMonoidHom
  have hcore : H.normalCore = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    have ha' : e.symm a ∈ K.normalCore := by
      intro g
      have hg := (Subgroup.mem_map_equiv (f := e) (K := K)).mp (ha (e g))
      simpa only [map_mul, map_inv, MulEquiv.symm_apply_apply] using hg
    rw [stabilizer_normalCore_eq_bot x, Subgroup.mem_bot] at ha'
    exact Subgroup.mem_bot.mpr (e.symm.injective (by simpa only [map_one] using ha'))
  have hdegrees : H.index = Nat.card X := (K.index_map_equiv e).trans
    (MulAction.index_stabilizer_of_transitive G x)
  rw [← hdegrees]
  exact exists_power_le_index_of_core_free_perfect_product H hcore hindex

/-- The square of the degree bounds the power given by any lower bound for
the index of a proper subgroup of the common factor. -/
theorem pow_le_sq_degree_of_perfect_product {r m : ℕ} {G T : Type} {X : Type*}
    [Group G] [Group T] [Finite T] [Nontrivial T] [Group.IsPerfect T]
    [MulAction G X] [MulAction.IsPretransitive G X] [FaithfulSMul G X] (x : X)
    (e : G ≃* (Fin r → T)) (hindex : ∀ J : Subgroup T, J ≠ ⊤ → m ≤ J.index) :
    m ^ r ≤ Nat.card X ^ 2 := by
  have : Finite G := Finite.of_injective e e.injective
  have : Finite X := Finite.of_surjective (fun g : G => g • x) (MulAction.exists_smul_eq G x)
  have : Nonempty X := ⟨x⟩
  exact pow_le_sq_of_power_bound Nat.card_pos (exists_power_le_degree_of_perfect_product x e hindex)

private theorem mul_le_pow_of_two_le {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : k * m ≤ m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    have hstep : k + 1 ≤ m * k := (show k + 1 ≤ 2 * k by omega).trans (Nat.mul_le_mul_right k hm)
    calc
      (k + 1) * m ≤ (m * k) * m := Nat.mul_le_mul_right m hstep
      _ = (k * m) * m := by rw [mul_comm m k]
      _ ≤ m ^ k * m := Nat.mul_le_mul_right m ih
      _ = m ^ (k + 1) := (pow_succ _ _).symm

/-- The product of the number of factors and a lower bound for the index of
a proper subgroup of the common factor is at most twice the degree. -/
theorem mul_le_twice_degree_of_perfect_product {r m : ℕ} {G T : Type} {X : Type*}
    [Group G] [Group T] [Finite T] [Nontrivial T] [Group.IsPerfect T]
    [MulAction G X] [MulAction.IsPretransitive G X] [FaithfulSMul G X] (x : X)
    (e : G ≃* (Fin r → T)) (hindex : ∀ J : Subgroup T, J ≠ ⊤ → m ≤ J.index) (hm : 2 ≤ m) :
    r * m ≤ 2 * Nat.card X := by
  obtain ⟨k, hk, hpow⟩ := exists_power_le_degree_of_perfect_product x e hindex
  calc
    r * m ≤ (2 * k) * m := Nat.mul_le_mul_right m hk
    _ = 2 * (k * m) := mul_assoc _ _ _
    _ ≤ 2 * Nat.card X := Nat.mul_le_mul_left _ ((mul_le_pow_of_two_le hm k).trans hpow)

end Erdos1163

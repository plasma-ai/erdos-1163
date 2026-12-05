module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Dimension of spaces fixed by a free cyclic permutation

For a permutation `g` of a finite set `I` whose cyclic group acts freely,
`finrank_le_div_of_cyclic_fixed` bounds the dimension of a subspace `L` of `I → K` by
`|I| / orderOf g` when every `f ∈ L` satisfies `f (g i) = f i` for all `i`. Under `g^4 = 1` with
`g^2` fixed-point-free, `finrank_le_div_four_of_semiregular_fixed` gives the bound `|I| / 4`.
-/

@[expose] public section

namespace Erdos1162

/-- A linear space of functions invariant under a permutation whose cyclic
group acts freely has dimension at most the number of orbits. -/
theorem finrank_le_div_of_cyclic_fixed {K I : Type*} [Field K] [Finite I]
    (g : Equiv.Perm I)
    (hfree : ∀ i : I, MulAction.stabilizer (Subgroup.zpowers g) i = ⊥)
    (L : Submodule K (I → K)) (hL : ∀ f ∈ L, ∀ i, f (g i) = f i) :
    Module.finrank K L ≤ Nat.card I / orderOf g := by
  classical
  let C := Subgroup.zpowers g
  let Ω := MulAction.orbitRel.Quotient C I
  let : Fintype I := Fintype.ofFinite I
  let : Fintype Ω := Fintype.ofFinite Ω
  have hfixed (f : L) (a : C) (i : I) : f.val (a.val i) = f.val i := by
    let S : Subgroup (Equiv.Perm I) := {
      carrier := {a | ∀ j, f.val (a j) = f.val j}
      one_mem' := fun _ => rfl
      mul_mem' := by
        intro a b ha hb j
        exact (ha (b j)).trans (hb j)
      inv_mem' := by
        intro a ha j
        calc
          f.val (a⁻¹ j) = f.val (a (a⁻¹ j)) := (ha (a⁻¹ j)).symm
          _ = f.val j := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
    have hS : C ≤ S := Subgroup.zpowers_le.mpr (hL f.val f.property)
    exact hS a.property i
  let ev : L →ₗ[K] (Ω → K) := {
    toFun f ω := f.val ω.out
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hval (f : L) (i : I) : ev f (Quotient.mk'' i) = f.val i := by
    let ω : Ω := Quotient.mk'' i
    have hrel : MulAction.orbitRel C I ω.out i := Quotient.exact (Quotient.out_eq ω)
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp hrel
    change a.val i = ω.out at ha
    change f.val ω.out = f.val i
    rw [← ha]
    exact hfixed f a i
  have hinj : Function.Injective ev := by
    intro f h he
    apply Subtype.ext
    funext i
    rw [← hval f i, ← hval h i, he]
  have hC : Nat.card C = orderOf g := Nat.card_zpowers g
  have hstab (i : I) : Nat.card (MulAction.stabilizer C i) = 1 := by
    change Nat.card (MulAction.stabilizer (Subgroup.zpowers g) i) = 1
    rw [hfree i, Subgroup.card_bot]
  have hcoset (ω : Ω) : Nat.card (C ⧸ MulAction.stabilizer C ω.out) = orderOf g := by
    have h := (MulAction.stabilizer C ω.out).index_mul_card
    rw [hstab ω.out, mul_one, hC, Subgroup.index_eq_card] at h
    exact h
  have hcard : Nat.card I = Nat.card Ω * orderOf g := by
    calc
      Nat.card I = Nat.card (Σ ω : Ω, C ⧸ MulAction.stabilizer C ω.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer C I)
      _ = ∑ ω : Ω, Nat.card (C ⧸ MulAction.stabilizer C ω.out) := Nat.card_sigma
      _ = _ := by
        simp only [hcoset,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
  calc
    _ ≤ Module.finrank K (Ω → K) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Nat.card Ω := by simp only [Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
    _ = Nat.card I / orderOf g := by rw [hcard,Nat.mul_div_cancel _ (orderOf_pos g)]

/-- If the square of a permutation of order dividing four is fixed-point-free,
each orbit has length four. -/
theorem finrank_le_div_four_of_semiregular_fixed {K I : Type*} [Field K] [Finite I]
    (g : Equiv.Perm I) (h4 : g ^ 4 = 1) (hfree : ∀ i : I, (g ^ 2) i ≠ i)
    (L : Submodule K (I → K)) (hL : ∀ f ∈ L, ∀ i, f (g i) = f i) :
    Module.finrank K L ≤ Nat.card I / 4 := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · let : IsEmpty I := hI
    let : Fintype I := Fintype.ofFinite I
    simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_of_isEmpty,
      Fintype.card_eq_zero, Nat.zero_div] using (Submodule.finrank_le L)
  · let x : I := Classical.choice hI
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : g ^ 2 ≠ 1 := fun he => hfree x (by simp [he])
    have hg : orderOf g = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
    rw [← hg]
    refine finrank_le_div_of_cyclic_fixed g ?_ L hL
    intro i
    rw [Subgroup.eq_bot_iff_forall]
    intro a ha
    obtain ⟨k,hk,hka⟩ := Finset.mem_image.mp
      (mem_zpowers_iff_mem_range_orderOf.mp a.property)
    rw [Finset.mem_range,hg] at hk
    have hkfix : (g ^ k) i = i := by
      rw [hka]
      exact ha
    have hdouble (m : ℕ) (hm : (g ^ m) i = i) : (g ^ (m * 2)) i = i := by
      simp only [pow_mul, pow_two, Equiv.Perm.mul_apply, hm]
    have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hkCases with rfl | rfl | rfl | rfl
    · apply Subtype.ext
      change a.val = (1 : Equiv.Perm I)
      simpa only [pow_zero] using hka.symm
    · exact (hfree i (hdouble 1 hkfix)).elim
    · exact (hfree i hkfix).elim
    · have h6 : g ^ 6 = g ^ 2 := by
        calc
          g ^ 6 = g ^ 4 * g ^ 2 := pow_add g 4 2
          _ = g ^ 2 := by rw [h4, one_mul]
      have hfix6 : (g ^ 6) i = i := hdouble 3 hkfix
      rw [h6] at hfix6
      exact (hfree i hfix6).elim

end Erdos1162

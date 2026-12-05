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
# Fixed spaces of fixed-point-free permutations of prime order

Let `g` be a fixed-point-free permutation of prime order `p` on a finite set `I`. If every function
`f` in a linear subspace `L` of `I → K` satisfies `f(g i) = f(i)` for every `i`, then
`finrank_le_div_of_prime_cycle_fixed` bounds the dimension of `L` by `|I|/p`, the number of cycles
of `g`.
-/

@[expose] public section

namespace Erdos1162

/-- A linear space of functions invariant under a fixed-point-free permutation
of prime order has dimension at most the number of its cycles. -/
theorem finrank_le_div_of_prime_cycle_fixed {K I : Type*} [Field K] [Finite I]
    {p : ℕ} (hp : p.Prime) (g : Equiv.Perm I) (hg : orderOf g = p)
    (hfree : ∀ i, g i ≠ i) (L : Submodule K (I → K))
    (hL : ∀ f ∈ L, ∀ i, f (g i) = f i) :
    Module.finrank K L ≤ Nat.card I / p := by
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
  have hC : Nat.card C = p := (Nat.card_zpowers g).trans hg
  have hstab (i : I) : Nat.card (MulAction.stabilizer C i) = 1 := by
    let S := MulAction.stabilizer C i
    have hdiv : Nat.card S ∣ p := hC ▸ S.card_subgroup_dvd_card
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · exact h
    · have htop : S = ⊤ := (Subgroup.card_eq_iff_eq_top S).mp (h.trans hC.symm)
      let a : C := ⟨g,Subgroup.mem_zpowers g⟩
      have ha : a ∈ S := htop ▸ Subgroup.mem_top a
      exact (hfree i ha).elim
  have hcoset (ω : Ω) : Nat.card (C ⧸ MulAction.stabilizer C ω.out) = p := by
    have h := (MulAction.stabilizer C ω.out).index_mul_card
    rw [hstab ω.out, mul_one, hC, Subgroup.index_eq_card] at h
    exact h
  have hcard : Nat.card I = Nat.card Ω * p := by
    calc
      Nat.card I = Nat.card (Σ ω : Ω, C ⧸ MulAction.stabilizer C ω.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer C I)
      _ = ∑ ω : Ω, Nat.card (C ⧸ MulAction.stabilizer C ω.out) := Nat.card_sigma
      _ = _ := by
        simp only [hcoset,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
  calc
    _ ≤ Module.finrank K (Ω → K) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Nat.card Ω := by simp only [Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
    _ = Nat.card I / p := by rw [hcard,Nat.mul_div_cancel _ hp.pos]

end Erdos1162

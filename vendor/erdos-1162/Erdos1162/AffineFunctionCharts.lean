module

public import Erdos1162.AffineFlipGroup
public import Erdos1162.DigitVectors
import Erdos1162.ElementaryBinaryActionChart
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Affine functions of a regular elementary binary action on eight pairs

In a chart identifying a regular action of `P` on eight pairs with the binary translations of
`(ZMod 2)³`, the affine functions are exactly the constant-plus-linear functions of the labels
(`mem_affineFunctions_iff_exists_coefficients`). For a regular elementary binary `P`,
`affineFunctions P` has dimension four (`finrank_affineFunctions`), the affine flip group has order
128 when `|P| = 8` (`card_affineFlipGroup`), and the constant function with the orbit indicators of
index-two subgroups spans the affine functions.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv
open scoped BigOperators

/-- The affine function with the given constant and linear coefficients in the pair chart. -/
def affineFunctionInChart (e : Fin 8 ≃ (Fin 3 → ZMod 2))
    (a : ZMod 2 × (Fin 3 → ZMod 2)) (j : Fin 8) : ZMod 2 :=
  a.1 + ∑ i, a.2 i * e j i

/-- In coordinates identifying a regular action with the binary translations, the affine
functions are exactly the constant-plus-linear functions of the pair labels. -/
theorem mem_affineFunctions_iff_exists_coefficients {P : Subgroup (Perm (Fin 8))}
    (e : Fin 8 ≃ (Fin 3 → ZMod 2)) (d : P → (Fin 3 → ZMod 2))
    (hd : Function.Surjective d)
    (he : ∀ (p : P) (j : Fin 8), e (p.val j) = e j + d p)
    {f : Fin 8 → ZMod 2} :
    f ∈ affineFunctions P ↔ ∃ a, affineFunctionInChart e a = f := by
  rw [mem_affineFunctions]
  constructor
  · intro hf
    let f₀ := f (e.symm 0)
    have hdiff (v w : Fin 3 → ZMod 2) :
        f (e.symm (v + w)) + f (e.symm v) = f (e.symm w) + f₀ := by
      obtain ⟨p, rfl⟩ := hd w
      have hp (y : Fin 3 → ZMod 2) : p.val (e.symm y) = e.symm (y + d p) := by
        apply e.injective
        simp only [he, Equiv.apply_symm_apply]
      simpa only [hp, zero_add] using hf p (e.symm v) (e.symm 0)
    let L₀ : (Fin 3 → ZMod 2) →+ ZMod 2 :=
      { toFun := fun v => f (e.symm v) + f₀
        map_zero' := CharTwo.add_self_eq_zero _
        map_add' := fun v w => by
          change f (e.symm (v + w)) + f₀ =
            (f (e.symm v) + f₀) + (f (e.symm w) + f₀)
          calc
            _ = (f (e.symm (v + w)) + f (e.symm v)) + (f (e.symm v) + f₀) := by
              rw [add_assoc, ← add_assoc (f (e.symm v)), CharTwo.add_self_eq_zero, zero_add]
            _ = _ := by rw [hdiff]; ac_rfl }
    let L := L₀.toZModLinearMap 2
    refine ⟨(f₀, fun i => L (Pi.single i 1)), funext fun j => ?_⟩
    have hsum : ∑ i : Fin 3, e j i • Pi.single i (1 : ZMod 2) = e j := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
        (Pi.basisFun (ZMod 2) (Fin 3)).sum_repr (e j)
    have hL := congrArg L hsum
    simp only [map_sum, map_smul, smul_eq_mul] at hL
    change f₀ + (∑ i : Fin 3, L (Pi.single i 1) * e j i) = f j
    simp only [mul_comm (L (Pi.single _ 1)), hL]
    change f₀ + (f (e.symm (e j)) + f₀) = f j
    rw [e.symm_apply_apply, add_comm (f j), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rintro ⟨a, rfl⟩ p j k
    have hplus (x : Fin 8) :
        affineFunctionInChart e a (p.val x) =
          affineFunctionInChart e a x + ∑ i, a.2 i * d p i := by
      simp only [affineFunctionInChart, he, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
    have hconst (x : Fin 8) :
        affineFunctionInChart e a (p.val x) + affineFunctionInChart e a x =
          ∑ i, a.2 i * d p i := by
      rw [hplus, add_comm (affineFunctionInChart e a x), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact (hconst j).trans (hconst k).symm

private theorem affineFunctionInChart_injective (e : Fin 8 ≃ (Fin 3 → ZMod 2)) :
    Function.Injective (affineFunctionInChart e) := by
  intro a b h
  have h0 : a.1 = b.1 := by
    simpa [affineFunctionInChart] using congrFun h (e.symm 0)
  apply Prod.ext h0
  funext i
  have he := congrFun h (e.symm (Pi.single i 1))
  rw [affineFunctionInChart, affineFunctionInChart, e.apply_symm_apply, h0] at he
  simpa [Pi.single_apply, Finset.sum_ite_eq'] using he

/-- The space of affine functions for a regular elementary binary action on eight points
has dimension four. -/
theorem finrank_affineFunctions (P : Subgroup (Perm (Fin 8)))
    [MulAction.IsPretransitive P (Fin 8)] (hsq : ∀ p : P, p ^ 2 = 1) :
    Module.finrank (ZMod 2) (affineFunctions P) = 4 := by
  obtain ⟨e, c, he⟩ := elementaryBinary_action_chart (G := P) (0 : Fin 8) 3
    (by simp) hsq
  let d : P → (Fin 3 → ZMod 2) := fun p => (c p).toAdd
  have hd : Function.Surjective d := fun y => c.surjective (Multiplicative.ofAdd y)
  have he' (p : P) (j : Fin 8) : e (p.val j) = e j + d p := (he p j).trans (add_comm _ _)
  let f (a : ZMod 2 × (Fin 3 → ZMod 2)) : affineFunctions P :=
    ⟨affineFunctionInChart e a, (mem_affineFunctions_iff_exists_coefficients e d hd he').mpr ⟨a, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h => affineFunctionInChart_injective e (congrArg Subtype.val h), fun g => by
      obtain ⟨a, ha⟩ := (mem_affineFunctions_iff_exists_coefficients e d hd he').mp g.property
      exact ⟨a, Subtype.ext ha⟩⟩
  have hcard : Nat.card (affineFunctions P) = 2 ^ 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fun]
    simp
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hcard
  exact (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))) hcard

/-- The affine flip group of a regular elementary binary group of order eight has order 128. -/
theorem card_affineFlipGroup (P : Subgroup (Perm (Fin 8))) [MulAction.IsPretransitive P (Fin 8)]
    (hP : Nat.card P = 8) (hsq : ∀ p : P, p ^ 2 = 1) :
    Nat.card (affineFlipGroup P) = 128 := by
  rw [card_affineFlipGroup_eq, hP, Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_affineFunctions P hsq]
  simp

/-- The constant-one function and the indicators of orbits of the index-two subgroups
of the pair translation group. -/
def affineOrbitIndicators (P : Subgroup (Perm (Fin 8))) : Set (Fin 8 → ZMod 2) :=
  {f | f = (fun _ => 1) ∨ ∃ H : Subgroup P, H.index = 2 ∧ ∃ x : Fin 8,
    f = Set.indicator (MulAction.orbit H x) (fun _ => 1)}

/-- The constant-one function and the indicators of orbits of index-two subgroups
span the affine functions on a regular elementary binary action. -/
theorem span_affineOrbitIndicators_eq_affineFunctions (P : Subgroup (Perm (Fin 8)))
    [MulAction.IsPretransitive P (Fin 8)] (hsq : ∀ p : P, p ^ 2 = 1) :
    Submodule.span (ZMod 2) (affineOrbitIndicators P) = affineFunctions P := by
  classical
  obtain ⟨e, c, he⟩ := elementaryBinary_action_chart (G := P) (0 : Fin 8) 3 (by simp) hsq
  have hregular (x : Fin 8) : Function.Injective (fun p : P => p • x) := by
    intro p q h
    have h' : (c p).toAdd + e x = (c q).toAdd + e x :=
      (he p x).symm.trans ((congrArg e h).trans (he q x))
    have heq : (c p).toAdd = (c q).toAdd := add_right_cancel h'
    exact c.injective heq
  have horbit (H : Subgroup P) (x : Fin 8) (p : P) :
      p • x ∈ MulAction.orbit H x ↔ p ∈ H := by
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨q, hq⟩ => hregular x hq ▸ q.property, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro f hf
    apply mem_affineFunctions.mpr
    intro p j k
    rcases hf with rfl | ⟨H, hH, x, rfl⟩
    · rfl
    · have hdiff (y : Fin 8) : Set.indicator (MulAction.orbit H x) (fun _ => (1 : ZMod 2))
          (p.val y) + Set.indicator (MulAction.orbit H x) (fun _ => (1 : ZMod 2)) y =
          if p ∈ H then 0 else 1 := by
        obtain ⟨q, rfl⟩ := MulAction.exists_smul_eq P x y
        change Set.indicator (MulAction.orbit H x) (fun _ => (1 : ZMod 2)) ((p * q) • x) +
          Set.indicator (MulAction.orbit H x) (fun _ => (1 : ZMod 2)) (q • x) = _
        rw [Set.indicator_apply, Set.indicator_apply, horbit, horbit, H.mul_mem_iff_of_index_two hH]
        by_cases hp : p ∈ H <;> by_cases hq : q ∈ H <;>
          simp [hp, hq, CharTwo.add_self_eq_zero]
      exact (hdiff j).trans (hdiff k).symm
  · intro f hf
    let d : P → (Fin 3 → ZMod 2) := fun p => (c p).toAdd
    have hd : Function.Surjective d := fun y => c.surjective (Multiplicative.ofAdd y)
    have he' (p : P) (j : Fin 8) : e (p.val j) = e j + d p := (he p j).trans (add_comm _ _)
    obtain ⟨a, rfl⟩ := (mem_affineFunctions_iff_exists_coefficients e d hd he').mp hf
    let S := Submodule.span (ZMod 2) (affineOrbitIndicators P)
    have hconstant : (fun _ : Fin 8 => (1 : ZMod 2)) ∈ S := Submodule.subset_span (Or.inl rfl)
    have hcoordinate (i : Fin 3) : (fun j : Fin 8 => e j i) ∈ S := by
      let m : P →* Multiplicative (ZMod 2) :=
        { toFun := fun p => Multiplicative.ofAdd (d p i)
          map_one' := by
            change Multiplicative.ofAdd ((c 1).toAdd i) = _
            rw [map_one]
            rfl
          map_mul' := fun p q => by
            change Multiplicative.ofAdd ((c (p * q)).toAdd i) = _
            rw [map_mul]
            rfl }
      have hm : Function.Surjective m := by
        intro b
        obtain ⟨p, hp⟩ := hd (Pi.single i b.toAdd)
        exact ⟨p, by simp [m, hp]⟩
      let H := m.ker
      have hH : H.index = 2 := by
        rw [Subgroup.index_ker, m.range_eq_top_of_surjective hm, Subgroup.card_top]
        simp
      let x := e.symm (Pi.single i 1)
      have hx : e x i = 1 := by simp [x]
      have hvalue (p : P) : e (p • x) i = d p i + 1 := by
        rw [he, Pi.add_apply, hx]
      apply Submodule.subset_span
      refine Or.inr ⟨H, hH, x, funext fun j => ?_⟩
      obtain ⟨p, rfl⟩ := MulAction.exists_smul_eq P x j
      have hbit : ∀ b : ZMod 2, b + 1 = if b = 0 then 1 else 0 := by decide +kernel
      rw [hvalue, Set.indicator_apply, horbit, hbit]
      by_cases hp : p ∈ H
      · have hp' : d p i = 0 := hp
        simp [hp, hp']
      · have hp' : d p i ≠ 0 := hp
        simp [hp, hp']
    have hf : affineFunctionInChart e a =
        a.1 • (fun _ : Fin 8 => (1 : ZMod 2)) +
          ∑ i : Fin 3, a.2 i • (fun j : Fin 8 => e j i) := by
      funext j
      simp [affineFunctionInChart, Finset.sum_apply, smul_eq_mul]
    rw [hf]
    exact S.add_mem (S.smul_mem _ hconstant) (S.sum_mem (fun i _ => S.smul_mem _ (hcoordinate i)))

end Erdos1162

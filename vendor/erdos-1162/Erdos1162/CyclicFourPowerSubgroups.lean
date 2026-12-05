module

public import Erdos1162.SubspaceProduct
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Subgroup count of powers of the cyclic group of order four

`card_subgroups_cyclicFourPower_le` bounds the number of subgroups of `G = (ℤ/4)^a` by
`16 (a + 1)² 2^(a²/2)`. For a subgroup `H`, let `N` be its intersection with the subgroup of squares
of `G`. The image of `H` in `G ⧸ N` lies in the kernel of squaring, and this kernel is elementary
abelian of order `2^a` with at most `4 (a + 1) 2^(a²/4)` subgroups.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

abbrev CyclicFourPower (a : ℕ) := Multiplicative (Fin a → ZMod 4)

private theorem card_subgroups_of_elementary_binary {G : Type} [CommGroup G] [Finite G]
    (a : ℕ) (hcard : Nat.card G = 2^a) (hpow : ∀ x : G, x^2 = 1) :
    (Nat.card (Subgroup G) : ℝ) ≤ 4*((a:ℝ)+1)*(2:ℝ)^((a:ℝ)^2/4) := by
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun g =>
    show g.toMul^2 = 1 from hpow g.toMul
  have hDim := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive G)
  change Nat.card G = Nat.card (ZMod 2)^Module.finrank (ZMod 2) (Additive G) at hDim
  rw [hcard,Nat.card_zmod] at hDim
  have ha : Module.finrank (ZMod 2) (Additive G) = a := by
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) hDim.symm
  let b := (Module.finBasisOfFinrankEq (ZMod 2) (Additive G) ha).equivFun
  let e₁ : Subgroup G ≃o AddSubgroup (Additive G) := Subgroup.toAddSubgroup
  let e₂ : AddSubgroup (Additive G) ≃o Submodule (ZMod 2) (Additive G) := AddSubgroup.toZModSubmodule 2
  let e := e₁.trans (e₂.trans (Submodule.orderIsoMapComap b))
  rw [Nat.card_congr e.toEquiv]
  exact card_binarySubspace_le_quadratic a

private def square (a : ℕ) : CyclicFourPower a →* CyclicFourPower a := powMonoidHom 2

private theorem square_eq_one_iff {a : ℕ} (x : CyclicFourPower a) :
    square a x = 1 ↔ ∀ i, x.toAdd i + x.toAdd i = 0 := by
  change x^2 = 1 ↔ _
  rw [pow_two]
  change x.toAdd + x.toAdd = 0 ↔ _
  simp only [funext_iff,Pi.add_apply,Pi.zero_apply]

private theorem square_ker_card (a : ℕ) : Nat.card (square a).ker = 2^a := by
  let e : (square a).ker ≃ (Fin a → {z : ZMod 4 // z+z=0}) :=
    { toFun := fun x i => ⟨x.val.toAdd i,(square_eq_one_iff x.val).mp x.property i⟩
      invFun := fun f => ⟨Multiplicative.ofAdd (fun i => (f i).val),
        (square_eq_one_iff _).mpr (fun i => (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_fin]
  have h : Nat.card {z : ZMod 4 // z+z=0} = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [h]

private theorem fourth_pow_eq_one {a : ℕ} (x : CyclicFourPower a) : x^4 = 1 := by
  change 4 • x.toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul (R := ZMod 4), show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_smul]

private theorem square_le_two_image (a : ℕ) : (square a).range ≤ (square a).ker := by
  rintro _ ⟨x,rfl⟩
  change (x^2)^2 = 1
  rw [← pow_mul]
  exact fourth_pow_eq_one x

private theorem square_range_card (a : ℕ) : Nat.card (square a).range = 2^a := by
  have hcard : Nat.card (CyclicFourPower a) = 4^a := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  have h := Subgroup.card_ker_mul_card_range (square a)
  rw [hcard,square_ker_card,show (4:ℕ)^a = 2^a*2^a by rw [← mul_pow]; rfl] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

private theorem quotient_square_ker_card (a : ℕ) (N : Subgroup (CyclicFourPower a))
    (hN : N ≤ (square a).range) :
    Nat.card (powMonoidHom (α := CyclicFourPower a ⧸ N) 2).ker = 2^a := by
  let q := QuotientGroup.mk' N
  let s := powMonoidHom (α := CyclicFourPower a ⧸ N) 2
  have hr : s.range = (square a).range.map q := by
    ext c
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨square a x,⟨x,rfl⟩,by change q (x^2) = (q x)^2; rw [map_pow]⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨q x,by change (q x)^2 = q (x^2); rw [map_pow]⟩
  have hk : q.ker ≤ (square a).range := by rw [QuotientGroup.ker_mk']; exact hN
  change Nat.card s.ker = 2^a
  rw [← Subgroup.index_range,hr,
    ((square a).range.index_map_eq (QuotientGroup.mk'_surjective N) hk),
    Subgroup.index_range,square_ker_card]

/-- A cyclic-four product has at most the square of the binary-subspace budget.
For each intersection with the square subgroup, the quotient of the chosen
subgroup lies in the square kernel of the corresponding quotient group. -/
theorem card_subgroups_cyclicFourPower_le (a : ℕ) :
    (Nat.card (Subgroup (CyclicFourPower a)) : ℝ) ≤
      16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2) := by
  classical
  let A := CyclicFourPower a
  let D := (square a).range
  let N (L : Subgroup D) : Subgroup A := L.map D.subtype
  have hND (L : Subgroup D) : N L ≤ D := Subgroup.map_subtype_le L
  let Q (L : Subgroup D) := A ⧸ N L
  let T (L : Subgroup D) : Subgroup (Q L) := (powMonoidHom (α := Q L) 2).ker
  let q (L : Subgroup D) : A →* Q L := QuotientGroup.mk' (N L)
  let L (H : Subgroup A) : Subgroup D := H.comap D.subtype
  have hNH (H : Subgroup A) : N (L H) ≤ H := Subgroup.map_comap_le _ _
  have hT (H : Subgroup A) : H.map (q (L H)) ≤ T (L H) := by
    rintro _ ⟨x,hx,rfl⟩
    change (q (L H) x)^2 = 1
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff (x^2)).mpr
    exact ⟨⟨x^2,x,rfl⟩, (show (⟨x^2,x,rfl⟩ : D) ∈ L H from H.pow_mem hx 2),rfl⟩
  let code (H : Subgroup A) : Σ L : Subgroup D, Subgroup (T L) :=
    ⟨L H,(H.map (q (L H))).comap (T (L H)).subtype⟩
  let decode (z : Σ L : Subgroup D, Subgroup (T L)) : Subgroup A :=
    (z.2.map (T z.1).subtype).comap (q z.1)
  have hRecover (H : Subgroup A) : decode (code H) = H := by
    change (((H.map (q (L H))).comap (T (L H)).subtype).map
      (T (L H)).subtype).comap (q (L H)) = H
    rw [Subgroup.map_comap_eq_self (show H.map (q (L H)) ≤ (T (L H)).subtype.range by
      rw [Subgroup.range_subtype]; exact hT H)]
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (hNH H)]
  have hNat := Nat.card_le_card_of_injective code (Function.LeftInverse.injective hRecover)
  have hCard : (Nat.card (Subgroup A) : ℝ) ≤ Nat.card (Σ S : Subgroup D, Subgroup (T S)) := by
    exact_mod_cast hNat
  let : Fintype (Subgroup D) := Fintype.ofFinite _
  rw [Nat.card_sigma,Nat.cast_sum] at hCard
  let B : ℝ := 4*((a:ℝ)+1)*(2:ℝ)^((a:ℝ)^2/4)
  have hCountT (S : Subgroup D) : (Nat.card (Subgroup (T S)) : ℝ) ≤ B := by
    apply card_subgroups_of_elementary_binary a (quotient_square_ker_card a (N S) (hND S))
    intro x
    apply Subtype.ext
    exact x.property
  have hCountD : (Nat.card (Subgroup D) : ℝ) ≤ B := by
    apply card_subgroups_of_elementary_binary a (square_range_card a)
    intro x
    apply Subtype.ext
    exact square_le_two_image a x.property
  apply hCard.trans
  calc
    _ ≤ ∑ _ : Subgroup D,B := Finset.sum_le_sum fun S _ => hCountT S
    _ = Nat.card (Subgroup D)*B := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ B*B := mul_le_mul_of_nonneg_right hCountD (by dsimp [B]; positivity)
    _ = _ := by
      dsimp [B]
      rw [show (a:ℝ)^2/2 = (a:ℝ)^2/4+(a:ℝ)^2/4 by ring,Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring

/-- info: 'Erdos1162.card_subgroups_cyclicFourPower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_subgroups_cyclicFourPower_le

end Erdos1162

module

public import Erdos1162.ActualTwoBlockWreath
public import Erdos1162.TenAdditiveDeletion
public import Erdos1162.NaturalFourQuotientCount
public import Erdos1162.TenActionPartition
import Erdos1162.FixedWidthColdBudget

/-!
# Ten-point affine actions on two blocks of five points

For `U ≤ S_10` charted into the wreath product of `R ≤ S_5` over two blocks, with a normal subgroup
`P` of order five in `R`, `ten_two_five_affine_minimal_polynomial` gives the even and odd polynomial
forward bounds when the translation kernel is a minimal normal subgroup of `U` containing its own
centralizer. The scalar part is compared through a faithful action of the scalar wreath product on
two blocks of four points.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped commutatorElement

namespace Erdos1162

open WreathProduct

private theorem two_block_power_floor_le (b : ℕ) : 2^(b/2)*5^(b/5) ≤ 2^b := by
  have hsq : (2^(b/2)*5^(b/5))^2 ≤ (2^b)^2 := by
    calc
      _ = 2^(2*(b/2))*(5^2)^(b/5) := by
        simp only [mul_pow,← pow_mul]
        rw [mul_comm (b/2) 2,mul_comm (b/5) 2]
      _ ≤ 2^b*(2^5)^(b/5) := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_left (by decide) _)
      _ ≤ 2^b*2^b := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := (pow_two _).symm
  exact le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hsq

private theorem minimal_self_centralizing_le_nontrivial_normal {G : Type} [Group G]
    (K N : Subgroup G) [K.Normal] [N.Normal]
    (hmin : ∀ A : Subgroup G, A.Normal → A ≤ K → A = ⊥ ∨ A = K)
    (hcent : Subgroup.centralizer (K : Set G) ≤ K) (hN : N ≠ ⊥) : K ≤ N := by
  rcases hmin (K ⊓ N) inferInstance inf_le_left with h | h
  · have hc : ⁅N,K⁆ = ⊥ := bot_unique ((Subgroup.commutator_le_inf N K).trans (by rw [inf_comm,h]))
    have hNK := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc).trans hcent
    exact False.elim (hN ((inf_eq_right.mpr hNK).symm.trans h))
  · exact h ▸ inf_le_right

private theorem card_five_units : Nat.card (ZMod 5)ˣ = 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Nat.card_eq_fintype_card,ZMod.card_units]

/-- The scalar wreath retains an honest faithful action on two four-point
blocks. -/
private noncomputable def twoBlockScalarPermutation : TwoBlockWreath (ZMod 5)ˣ →* Perm (Fin 8) :=
  let e := Finite.equivFinOfCardEq card_five_units
  ((Equiv.prodCongr e (Equiv.refl (Fin 2))).trans finProdFinEquiv).permCongrHom.toMonoidHom.comp
    (WreathProduct.toPerm (ZMod 5)ˣ TwoBlockTop (Fin 2) (ZMod 5)ˣ)

private theorem twoBlockScalarPermutation_injective : Function.Injective twoBlockScalarPermutation := by
  let e := Finite.equivFinOfCardEq card_five_units
  exact ((Equiv.prodCongr e (Equiv.refl (Fin 2))).trans finProdFinEquiv).permCongrHom.injective.comp
    WreathProduct.toPerm_injective

private theorem ten_odd_polynomial_of_exponential_average
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P n) ≤
        C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    OddFamilyPolynomialForwardBound P := by
  intro k
  refine ⟨C * (2 : ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,eventually_shifted_pow_le_mul_two_rpow 1 k hc]
    with n hn hrow hpoly
  intro _
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-(c/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc.le (by norm_num))) (Nat.cast_nonneg _))
  have hp : (2:ℝ)^(-c*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    have hmul := mul_le_mul_of_nonneg_right hpoly
      (show 0 ≤ (2:ℝ)^(-c*n) by positivity)
    rw [mul_assoc,← Real.rpow_add (by norm_num),
      show c*n/2+(-c*n) = -(c/2)*n by ring] at hmul
    rw [show ((1+1:ℕ):ℝ) = 2 by norm_num] at hmul
    exact hmul.trans (mul_le_of_le_one_right (by positivity) hhalf)
  let S : ℝ := ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)
  calc
    _ ≤ C * (2:ℝ)^(-c*n) / n * S := hrow
    _ ≤ C * ((2:ℝ)^k / ((n+1:ℕ):ℝ)^k) * (1+S) :=
      mul_le_mul ((div_le_self (by positivity) hnR).trans
        (mul_le_mul_of_nonneg_left hp hC)) (le_add_of_nonneg_left zero_le_one) hS (by positivity)
    _ = _ := by ring

/-- A minimal self-centralizing translation group leaves the full
epimorphism as the only axis outside the scalar comparator. -/
theorem ten_two_five_affine_minimal_polynomial
    (U : Subgroup (Perm (Fin 10))) (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5)
    (hmin : ∀ N : Subgroup U, N.Normal →
      N ≤ ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker →
      N = ⊥ ∨ N = ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker)
    (hcent : Subgroup.centralizer
      (((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker : Set U) ≤
      ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let φ := QuotientGroup.mk' P
  let ψ := (WreathProduct.map φ).comp B.hom
  let K := ψ.ker
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding (by decide : Nat.Prime 5) R P hP
  let transport := (WreathProduct.map j).comp (QuotientGroup.kerLift ψ)
  have htransport : Function.Injective transport :=
    (WreathProduct.map_injective hj).comp (QuotientGroup.kerLift_injective ψ)
  let f := twoBlockScalarPermutation.comp transport
  have hf : Function.Injective f := twoBlockScalarPermutation_injective.comp htransport
  let C := f.range
  let D := Nat.card U^Nat.card TwoBlockTop*(Nat.card (R ≃* R)+1)
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ D*2^b+Nat.card (OrbitQuotientMap J C) := by
    have hc := card_orbitQuotientMap_le_of_ker_le J (QuotientGroup.mk' K)
      (QuotientGroup.mk'_surjective K) (fun N hN hbot => by
        let := hN
        rw [QuotientGroup.ker_mk']
        exact minimal_self_centralizing_le_nontrivial_normal K N hmin hcent hbot)
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hc
    have hfull := B.epimorphisms_le (r := 5) (M := Nat.card (R ≃* R)+1)
      (fun _ F => normal_prime_cycle_epimorphisms_le (by decide : Nat.Prime 5) R P hP F) b J
    rw [add_comm]
    exact hc.trans (Nat.add_le_add_left (hfull.trans
      (Nat.mul_le_mul_left D (two_block_power_floor_le b))) _)
  obtain ⟨A,hA,hrow⟩ := ten_additive_quotient_comparison_forward_row U C D hcomp
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average (c := 1/256) hA (by norm_num)
      (hrow.mono fun _ h _ => h),
    ten_odd_polynomial_of_exponential_average (c := 1/256) hA (by norm_num) hrow⟩

end Erdos1162

/-- info: 'Erdos1162.ten_two_five_affine_minimal_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ten_two_five_affine_minimal_polynomial

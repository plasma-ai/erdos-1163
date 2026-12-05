module

public import Erdos1162.CentralBinaryAxisEvenRow
public import Erdos1162.CyclicCenterEpimorphismCount
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.SylowRestriction
import all Erdos1162.CyclicOrbitDeletion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eight-point axes with a unique central involution, conditional form

`BinaryPermutationClassSquareBound` asserts `k(T)² ≤ 3^b` for each 2-subgroup `T ≤ S_b`, where
`k(T)` counts conjugacy classes. Assuming this bound,
`card_surjective_hom_le_of_binary_class_square_bound` bounds the number of epimorphisms from
`J ≤ S_b` onto a finite 2-group `Q` with a unique central involution by `|Aut Q| 2^((4/5)b)`. The
same assumption gives an even polynomial forward bound for marked eight-point actions whose quotient
by the local kernel has this property.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- The class bound on actual binary permutation groups in their original degree. -/
def BinaryPermutationClassSquareBound : Prop :=
  ∀ b : ℕ, ∀ T : Subgroup (Perm (Fin b)), IsPGroup 2 T → Nat.card (ConjClasses T)^2 ≤ 3^b

/-- A finite binary group whose center has precisely one nonidentity involution. -/
def HasUniqueCentralBinaryInvolution (Q : Type) [Group Q] : Prop :=
  IsPGroup 2 Q ∧ ∃ z : Q, z ∈ Subgroup.center Q ∧ z^2 = 1 ∧ z ≠ 1 ∧
    ∀ x : Q, x ∈ Subgroup.center Q → x^2 = 1 → x ≠ 1 → x = z

private theorem class_square_slope {c b : ℕ} (hc : 0 < c) (hle : c^2 ≤ 3^b) :
    (c : ℝ) ≤ (2:ℝ)^((4/5:ℝ)*b) := by
  have h₃ := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : 0 < (3:ℝ)^5) (by norm_num : (3:ℝ)^5 ≤ (2:ℝ)^8)
  simp only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),Nat.cast_ofNat,mul_one] at h₃
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : 0 < (c:ℝ)^2) (by exact_mod_cast hle : (c:ℝ)^2 ≤ (3:ℝ)^b)
  simp only [Real.logb_pow,Nat.cast_ofNat] at h
  calc
    _ = (2:ℝ)^(Real.logb 2 c) := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [mul_le_mul_of_nonneg_left (show Real.logb 2 3 ≤ 8/5 by linarith) (Nat.cast_nonneg (α := ℝ) b)]

/-- The squared class-number bound controls the surjections onto a finite binary group with a
unique central involution. -/
theorem card_surjective_hom_le_of_binary_class_square_bound
    (hclass : BinaryPermutationClassSquareBound) {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (Q : Type) [Group Q] [Finite Q] (hQ : HasUniqueCentralBinaryInvolution Q) :
    (Nat.card {f : J →* Q // Function.Surjective f} : ℝ) ≤
      Nat.card (Q ≃* Q) * (2 : ℝ) ^ ((4 / 5 : ℝ) * b) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 J) := inferInstance
  obtain ⟨hQ, z, hz, hz2, hz1, hunique⟩ := hQ
  let T := (P : Subgroup J).map J.subtype
  let e : (P : Subgroup J) ≃* T := (P : Subgroup J).equivMapOfInjective J.subtype J.subtype_injective
  have hclasses : Nat.card (ConjClasses (P : Subgroup J)) ≤ Nat.card (ConjClasses T) := by
    apply Nat.card_le_card_of_injective (ConjClasses.map e.toMonoidHom)
    refine Function.LeftInverse.injective (g := ConjClasses.map e.symm.toMonoidHom) ?_
    intro c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    change ConjClasses.mk (e.symm (e x)) = ConjClasses.mk x
    rw [MulEquiv.symm_apply_apply]
  have hsquare : Nat.card (ConjClasses (P : Subgroup J)) ^ 2 ≤ 3 ^ b :=
    (Nat.pow_le_pow_left hclasses 2).trans (hclass b T (P.isPGroup'.map J.subtype))
  have hcount := (card_surjective_hom_le_card_surjective_hom_sylow hQ P).trans
    (CyclicCenterEpimorphismCount.card_epimorphisms_le_card_conjClasses_mul_card_aut_of_unique_central_involution
      (J := (P : Subgroup J)) hQ z hz hz2 hz1 hunique)
  calc
    _ ≤ (Nat.card (Q ≃* Q) : ℝ) * Nat.card (ConjClasses (P : Subgroup J)) := by
      rw [mul_comm]
      exact_mod_cast hcount
    _ ≤ _ := mul_le_mul_of_nonneg_left (class_square_slope Nat.card_pos hsquare) (Nat.cast_nonneg _)

private theorem card_pointed_exact_eight_axis_le_of_class_bound
    (hclass : BinaryPermutationClassSquareBound) {b : ℕ}
    (U : Subgroup (Perm (Fin 8))) (N : Subgroup U) [N.Normal]
    (hQ : HasUniqueCentralBinaryInvolution (U ⧸ N)) :
    (Nat.card {H : Subgroup (Perm (Fin (b+8))) //
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N} : ℝ) ≤
        ((b+8).descFactorial 8:ℝ) * (Nat.card ((U ⧸ N) ≃* (U ⧸ N)) * (2:ℝ)^((4/5:ℝ)*b)) *
          Nat.card (Subgroup (Perm (Fin b))) := by
  classical
  let Src := {H : Subgroup (Perm (Fin (b+8))) //
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N}
  let Rows (u : Fin 8 ↪ Fin (b+8)) := {H : Subgroup (Perm (Fin (b+8))) //
    InducesLocalAction H u U ∧ localKernel H u U = N}
  let mark (x : Src) : Σ u : Fin 8 ↪ Fin (b+8), Rows u :=
    ⟨x.property.choose,x.val,x.property.choose_spec⟩
  have hc := Nat.card_le_card_of_injective mark (fun _ _ h => Subtype.ext
    (congrArg (fun y : Σ u : Fin 8 ↪ Fin (b+8), Rows u => y.2.val) h))
  rw [Nat.card_sigma] at hc
  have hreal : (Nat.card Src : ℝ) ≤ ∑ u, (Nat.card (Rows u) : ℝ) := by exact_mod_cast hc
  apply hreal.trans
  calc
    _ ≤ ∑ _ : Fin 8 ↪ Fin (b+8), ∑ _ : Subgroup (Perm (Fin b)),
        (Nat.card ((U ⧸ N) ≃* (U ⧸ N)) * (2:ℝ)^((4/5:ℝ)*b)) := by
      apply Finset.sum_le_sum
      intro u _
      apply (show (Nat.card (Rows u):ℝ) ≤ ∑ J : Subgroup (Perm (Fin b)),
        (Nat.card {f : J →* U ⧸ N // Function.Surjective f}:ℝ) by
          exact_mod_cast card_inducesLocalAction_exact_axis_le u U N).trans
      exact Finset.sum_le_sum (fun J _ => card_surjective_hom_le_of_binary_class_square_bound hclass J _ hQ)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [Nat.card_eq_fintype_card (α := Fin 8 ↪ Fin (b+8)), Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin]
      ring

/-- A specified eight-point axis with one central involution has a
strict polynomial forward bound under the binary permutation class bound. -/
theorem unique_central_involution_exact_axis_even_polynomial
    (hclass : BinaryPermutationClassSquareBound)
    (U : Subgroup (Perm (Fin 8))) (N : Subgroup U) [N.Normal]
    (hQ : HasUniqueCentralBinaryInvolution (U ⧸ N)) :
    EvenFamilyPolynomialForwardBound (fun _ H =>
      ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N) := by
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N
  let D : ℝ := Nat.card ((U ⧸ N) ≃* (U ⧸ N))
  obtain ⟨K,hK,hrow⟩ := strict_width_cold_budget 8 D (4/5) (by dsimp [D]; positivity) (by norm_num)
  have hrec : ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+8) (P (b+8)) ≤
      K*(2:ℝ)^(-(1/10:ℝ)*b)*subgroupFamilyRatio b (fun _ => True) := by
    filter_upwards [hrow] with b hb
    have hc := card_pointed_exact_eight_axis_le_of_class_bound (b := b) hclass U N hQ
    apply (div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos _).le).trans
    simpa only [D,subgroupFamilyRatio,Nat.card_subtype_true,Nat.reduceDiv,Nat.cast_ofNat,
      show ((4:ℝ)/4-4/5)/2 = 1/10 by norm_num,mul_div_assoc] using hb
  intro k
  refine ⟨K*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 8).eventually hrec, eventually_ge_atTop 16,
    eventually_shifted_pow_le_mul_two_rpow 1 k (by norm_num : 0 < (1/20:ℝ))]
    with n hn hsize hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/20:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/20:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/20:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/20:ℝ)*n/2+-(1/20)*n = -((1/20)/2)*n by ring] at h
  let b := n-8
  have hnb : b+8 = n := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hsum : subgroupFamilyRatio b (fun _ => True) ≤ evenForwardSum n :=
    (Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by dsimp [b]; omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hexp : (2:ℝ)^(-(1/10:ℝ)*b) ≤ (2:ℝ)^(-(1/20:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hhalf : (2:ℝ)^(-((1/20:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hrate : (2:ℝ)^(-(1/20:ℝ)*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply hpoly.trans
    simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf
  change subgroupFamilyRatio (b+8) (P (b+8)) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

/-- The exact local quotient of a marked eight-point orbit has one
nonidentity central involution. -/
def HasBinaryCharacterAxisEight {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n), InducesLocalAction H u U ∧
    ∃ N : {N : Subgroup U // N.Normal}, localKernel H u U = N.val ∧
      (letI := N.property; HasUniqueCentralBinaryInvolution (U ⧸ N.val))

/-- Sum the unique-involution count over the finite collection of exact
local actions and axes. -/
theorem binary_character_axis_eight_even_polynomial_of_class_bound
    (hclass : BinaryPermutationClassSquareBound) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasBinaryCharacterAxisEight H) := by
  let T := Σ U : Subgroup (Perm (Fin 8)),
    {N : {N : Subgroup U // N.Normal} // letI := N.property; HasUniqueCentralBinaryInvolution (U ⧸ N.val)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
    ∃ u, InducesLocalAction H u t.1 ∧ localKernel H u t.1 = t.2.val.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) := by
    let := t.2.val.property
    exact unique_central_involution_exact_axis_even_polynomial hclass t.1 t.2.val.val t.2.property
  apply (even_family_polynomial_exists_finite P hrow).mono
  rintro n _ H ⟨U,u,hu,N,hN,hc⟩
  exact ⟨⟨U,⟨N,hc⟩⟩,u,hu,hN⟩

/-- info: 'Erdos1162.card_surjective_hom_le_of_binary_class_square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_surjective_hom_le_of_binary_class_square_bound

/-- info: 'Erdos1162.binary_character_axis_eight_even_polynomial_of_class_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_character_axis_eight_even_polynomial_of_class_bound

end Erdos1162

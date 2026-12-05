module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Erdos1162.CenterlessKernelLifting
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-!
# Epimorphisms onto 2-groups with a unique central involution

In a finite 2-group `Q` with a unique central involution `z`, every nontrivial normal subgroup
contains `z`. For epimorphisms `f : J → Q` from a finite group, the class functions taking values
`1` on `ker f`, `-1` on the fibre of `z` and `0` elsewhere are orthogonal under summation over `J`
when the kernels differ. The number of distinct kernels is at most the number of conjugacy classes
of `J`, and the epimorphism count is at most that class count times `|Aut Q|`.
-/

public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace Erdos1162
namespace CyclicCenterEpimorphismCount

variable {J Q : Type*} [Group J] [Group Q]

private theorem involution_mem_of_normal_ne_bot [Finite Q] (hQ : IsPGroup 2 Q)
    (z : Q)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z)
    (M : Subgroup Q) [M.Normal] (hM : M ≠ ⊥) : z ∈ M := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent Q := hQ.isNilpotent
  let L := M ⊓ Subgroup.center Q
  have hL : L ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hM
  have : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp
    (L.one_lt_card_iff_ne_bot.mpr hL)
  have hdvd : 2 ∣ Nat.card L :=
    (hQ.to_subgroup L).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have horder : orderOf (x : Q) = 2 := (Subgroup.orderOf_coe x).trans hx
  have hx2 : (x : Q) ^ 2 = 1 := horder ▸ pow_orderOf_eq_one (x : Q)
  have hx1 : (x : Q) ≠ 1 := fun he => (by decide : (2 : ℕ) ≠ 1)
    (horder.symm.trans (orderOf_eq_one_iff.mpr he))
  exact hunique x x.property.2 hx2 hx1 ▸ x.property.1

private theorem epimorphism_kernel_card [Finite J] (f : {f : J →* Q // Function.Surjective f}) :
    Nat.card f.val.ker * Nat.card Q = Nat.card J := by
  have hindex : f.val.ker.index = Nat.card Q := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr f.property, Subgroup.card_top]
  rw [← hindex, Subgroup.card_mul_index]

private theorem exists_kernel_element_of_ne [Finite J] [Finite Q]
    (hQ : IsPGroup 2 Q) (z : Q)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z)
    (f g : {f : J →* Q // Function.Surjective f}) (hne : f.val.ker ≠ g.val.ker) :
    ∃ a : J, f.val a = z ∧ g.val a = 1 := by
  let M := g.val.ker.map f.val
  let : M.Normal := (inferInstance : g.val.ker.Normal).map f.val f.property
  have hM : M ≠ ⊥ := by
    intro he
    have hle : g.val.ker ≤ f.val.ker := (Subgroup.map_eq_bot_iff _).mp he
    have hcard : Nat.card f.val.ker = Nat.card g.val.ker :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos
        ((epimorphism_kernel_card f).trans (epimorphism_kernel_card g).symm)
    exact hne (Subgroup.eq_of_le_of_card_ge hle hcard.le).symm
  obtain ⟨a, ha, hfa⟩ := involution_mem_of_normal_ne_bot hQ z hunique M hM
  exact ⟨a, hfa, ha⟩

private noncomputable def involutionSign (z x : Q) : ℚ :=
  if x = 1 then 1 else if x = z then -1 else 0

private theorem involutionSign_mul (z x : Q) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1) :
    involutionSign z (z * x) = -involutionSign z x := by
  have hzz : z * z = 1 := by simpa only [pow_two] using hz2
  have hleft : z * x = 1 ↔ x = z := by
    rw [← hzz, mul_left_cancel_iff]
  have hright : z * x = z ↔ x = 1 := by
    conv_lhs => rhs; rw [← mul_one z]
    exact mul_left_cancel_iff
  by_cases hx : x = 1
  · subst x
    simp [involutionSign, hz1]
  by_cases hxz : x = z
  · subst x
    simp [involutionSign, hz1, hzz]
  simp [involutionSign, hleft, hright, hx, hxz]

private theorem involutionSign_conj (z x y : Q) (hz : z ∈ Subgroup.center Q) :
    involutionSign z (y * x * y⁻¹) = involutionSign z x := by
  let e := MulAut.conj y
  change involutionSign z (e x) = involutionSign z x
  have hez : e z = z := by
    change y * z * y⁻¹ = z
    rw [Subgroup.mem_center_iff.mp hz y, mul_assoc, mul_inv_cancel, mul_one]
  have he1 : e x = 1 ↔ x = 1 := e.map_eq_one_iff
  have heq : e x = z ↔ x = z := by
    conv_lhs => rhs; rw [← hez]
    exact e.injective.eq_iff
  simp only [involutionSign, he1, heq]

private noncomputable def classSign (f : J →* Q) (z : Q)
    (hz : z ∈ Subgroup.center Q) : ConjClasses J → ℚ :=
  Quotient.lift (fun x : J => involutionSign z (f x)) (by
    intro x y h
    change IsConj x y at h
    obtain ⟨a, rfl⟩ := isConj_iff.mp h
    rw [map_mul, map_mul, map_inv, involutionSign_conj z (f x) (f a) hz])

private theorem classSign_mk (f : J →* Q) (z : Q)
    (hz : z ∈ Subgroup.center Q) (x : J) :
    classSign f z hz (ConjClasses.mk x) = involutionSign z (f x) := rfl

private noncomputable def classPair [Fintype J] (u : ConjClasses J → ℚ) :
    (ConjClasses J → ℚ) →ₗ[ℚ] ℚ :=
  ∑ x : J, u (ConjClasses.mk x) • LinearMap.proj (ConjClasses.mk x)

private theorem classPair_apply [Fintype J] (u v : ConjClasses J → ℚ) :
    classPair u v = ∑ x : J, u (ConjClasses.mk x) * v (ConjClasses.mk x) := by
  simp [classPair, LinearMap.sum_apply]

private theorem classPair_self_pos [Fintype J] (f : J →* Q) (z : Q)
    (hz : z ∈ Subgroup.center Q) : 0 < classPair (classSign f z hz) (classSign f z hz) := by
  rw [classPair_apply]
  apply Finset.sum_pos' (fun x _ => mul_self_nonneg _)
  exact ⟨1, Finset.mem_univ _, by simp [classSign_mk, involutionSign]⟩

private theorem classPair_eq_zero_of_ne [Fintype J] [Finite Q]
    (hQ : IsPGroup 2 Q) (z : Q) (hz : z ∈ Subgroup.center Q)
    (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z)
    (f g : {f : J →* Q // Function.Surjective f}) (hne : f.val.ker ≠ g.val.ker) :
    classPair (classSign f.val z hz) (classSign g.val z hz) = 0 := by
  obtain ⟨a, hfa, hga⟩ := exists_kernel_element_of_ne hQ z hunique f g hne
  rw [classPair_apply]
  simp only [classSign_mk]
  have h := Equiv.sum_comp (Equiv.mulLeft a)
      (fun x : J => involutionSign z (f.val x) * involutionSign z (g.val x))
  simp only [Equiv.coe_mulLeft, map_mul, hfa, hga, one_mul,
    involutionSign_mul z _ hz2 hz1, neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- For a finite binary group with a unique central involution, the number of kernels of
epimorphisms onto it is bounded by the number of conjugacy classes of the source group. -/
theorem card_kernels_le_card_conjClasses_of_unique_central_involution
    [Finite J] [Finite Q] (hQ : IsPGroup 2 Q)
    (z : Q) (hz : z ∈ Subgroup.center Q) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z) :
    Nat.card (Set.range (fun f : {f : J →* Q // Function.Surjective f} => f.val.ker)) ≤
      Nat.card (ConjClasses J) := by
  classical
  let K := Set.range (fun f : {f : J →* Q // Function.Surjective f} => f.val.ker)
  let : Fintype J := Fintype.ofFinite J
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (ConjClasses J) := Fintype.ofFinite (ConjClasses J)
  let ep (k : K) : {f : J →* Q // Function.Surjective f} := k.property.choose
  have hep (k : K) : (ep k).val.ker = k.val := k.property.choose_spec
  let phi (k : K) : ConjClasses J → ℚ := classSign (ep k).val z hz
  have hind : LinearIndependent ℚ phi := by
    apply linearIndependent_iff'.mpr
    intro s a ha i hi
    have hor := congrArg (classPair (phi i)) ha
    rw [map_sum, map_zero] at hor
    simp only [map_smul, smul_eq_mul] at hor
    rw [Finset.sum_eq_single i] at hor
    · exact (mul_eq_zero.mp hor).resolve_right
        (ne_of_gt (classPair_self_pos (ep i).val z hz))
    · intro j _ hji
      have hker : (ep i).val.ker ≠ (ep j).val.ker := by
        rw [hep, hep]
        exact fun h => hji (Subtype.ext h.symm)
      rw [show classPair (phi i) (phi j) = 0 from
        classPair_eq_zero_of_ne hQ z hz hz2 hz1 hunique (ep i) (ep j) hker, mul_zero]
    · exact fun h => (h hi).elim
  have hcard := hind.fintype_card_le_finrank
  rw [Module.finrank_pi] at hcard
  change Nat.card K ≤ Nat.card (ConjClasses J)
  simpa only [Nat.card_eq_fintype_card] using hcard

/-- The number of epimorphisms for each kernel is the number of target automorphisms. -/
theorem card_epimorphisms_le_card_conjClasses_mul_card_aut_of_unique_central_involution
    [Finite J] [Finite Q] (hQ : IsPGroup 2 Q)
    (z : Q) (hz : z ∈ Subgroup.center Q) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hunique : ∀ x : Q, x ∈ Subgroup.center Q → x ^ 2 = 1 → x ≠ 1 → x = z) :
    Nat.card {f : J →* Q // Function.Surjective f} ≤
      Nat.card (ConjClasses J) * Nat.card (Q ≃* Q) := by
  let K := Set.range (fun f : {f : J →* Q // Function.Surjective f} => f.val.ker)
  have hlabel := card_surjective_le_card_mul_card_mulAut
    (fun f => (⟨f.val.ker, f, rfl⟩ : K))
    (fun f g h => congrArg (fun k : K => k.val) h)
  exact hlabel.trans (Nat.mul_le_mul_right _
    (card_kernels_le_card_conjClasses_of_unique_central_involution
      (J := J) hQ z hz hz2 hz1 hunique))

end CyclicCenterEpimorphismCount
end Erdos1162

module

public import Erdos1162.OddAdditiveMarkedPredecessor
public import Erdos1162.OrbitQuotientCover
import all Erdos1162.EvenPredecessorNormalAxes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Odd forward bounds from marked predecessors and normal axes

For even `w ≥ 2` and `U ≤ S_w`, assume `EvenRemainderHasPolynomialForwardBounds`. A polynomial
quotient comparison on `w-1` labels or a faithful action there gives every odd polynomial forward
bound for subgroups inducing `U`. When every proper quotient acts faithfully on `w-1` labels,
`odd_local_action_polynomial_of_proper_quotients_and_full_moment` uses an eventual bound on full
epimorphisms summed over `J ≤ S_b`, relative to the subgroup count in degree `b+v` with `v ≤ w`,
while `odd_local_action_polynomial_of_proper_quotients` uses an eventual bound uniform in `J`, each
under its stated exponent margin.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private local instance finiteOddMarkedMonoidHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem epimorphism_count_sum_le_safe_predecessors {b v : ℕ} {Q : Type}
    [Group Q] [Finite Q] (hv : Odd v) (f : Q →* Perm (Fin v)) (hf : Function.Injective f) :
    (∑ J : Subgroup (Perm (Fin b)), Nat.card (Onto J Q)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+v))) // SafeOddSupportPredecessor H} := by
  classical
  let V := f.range
  let e : Q ≃* V := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  apply (show (∑ J : Subgroup (Perm (Fin b)), Nat.card (Onto J Q)) ≤
      ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V) by
    apply Finset.sum_le_sum
    intro J _
    rw [Nat.card_congr (epimorphismsEquiv (G := J) e)]
    exact Nat.card_le_card_of_injective epimorphismsEmbedding
      (epimorphismsEmbedding (G := J) (Q := V)).injective).trans
  exact card_odd_local_quotient_maps_sum_le_safe_predecessors hv V

/-- An odd-size marked predecessor pays a polynomial quotient comparison. -/
theorem odd_local_action_polynomial_of_marked_comparator
    {w D d : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w)))
    (L : Subgroup (Perm (Fin (w-1))))
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D*(b+1)^d*Nat.card (OrbitQuotientMap J L))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  have hv : Odd (w-1) := by
    obtain ⟨x,hx⟩ := hew
    exact ⟨x-1,by omega⟩
  have hpre := subgroupFamilyRatio_le_marked_predecessor (show 0 < w by omega) U L
    (fun _ H => SafeOddSupportPredecessor H)
    (fun _ _ ⟨_,h⟩ => safeOddSupportPredecessor_of_induced_odd_support hv h) hcomp
  exact odd_forward_row_of_even_predecessor _ _ _ (fun n => familyRatio_nonneg n _)
    (w+d+3) (64*(D:ℝ)) (by positivity) (hpre.mono fun _ h _ => h)
    (even_safe_odd_support_predecessor_polynomial heven)

/-- A faithful odd-size comparator supplies the exact marked predecessor. -/
theorem odd_local_action_polynomial_of_faithful_predecessor
    {w : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w)))
    (f : U →* Perm (Fin (w-1))) (hf : Function.Injective f)
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let L := f.range
  let e : U ≃* L := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  apply odd_local_action_polynomial_of_marked_comparator (D := 1) (d := 0) hw hew U L _ heven
  intro b J
  simpa only [pow_zero,mul_one,one_mul] using (orbit_quotient_maps_congr J e).le

/-- When each proper normal quotient has a faithful predecessor action,
only the full epimorphisms contribute to the additive error. -/
theorem odd_local_action_polynomial_of_proper_quotients_and_full_moment
    {w : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w))) (v : ℕ) (hv : v ≤ w)
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/8 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin (w-1)), Function.Injective f)
    (hfull : ∀ᶠ b : ℕ in atTop,
      (∑ J : Subgroup (Perm (Fin b)), (Nat.card {f : J →* U // Function.Surjective f} : ℝ)) ≤
        D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v)))))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let Ax := {N : Subgroup U // N.Normal}
  let : Fintype Ax := Fintype.ofFinite _
  let z : Ax := ⟨⊥,Subgroup.normal_bot⟩
  let A : ℝ := (Finset.univ.erase z : Finset Ax).card
  have hOdd : Odd (w-1) := by
    obtain ⟨x,hx⟩ := hew
    exact ⟨x-1,by omega⟩
  apply odd_polynomial_of_additive_marked_predecessor hw hew U v hv
    (A := A) (by positivity) hD ha hmargin _ heven
  filter_upwards [hfull] with b hb
  intro _
  let count (N : Ax) (J : Subgroup (Perm (Fin b))) : ℝ :=
    letI := N.property
    Nat.card (Onto J (U ⧸ N.val))
  have haxis (N : Ax) (hN : N ∈ Finset.univ.erase z) :
      (∑ J : Subgroup (Perm (Fin b)), count N J) ≤
        Nat.card {H : Subgroup (Perm (Fin (b+(w-1)))) // SafeOddSupportPredecessor H} := by
    let : N.val.Normal := N.property
    obtain ⟨f,hf⟩ := haxes N.val (fun he => (Finset.mem_erase.mp hN).1 (Subtype.ext he))
    unfold count
    rw [← Nat.cast_sum]
    exact_mod_cast epimorphism_count_sum_le_safe_predecessors (b := b) hOdd f hf
  have hz (J : Subgroup (Perm (Fin b))) :
      count z J = (Nat.card {f : J →* U // Function.Surjective f} : ℝ) := by
    change (Nat.card (Onto J (U ⧸ (⊥ : Subgroup U))) : ℝ) = _
    rw [Nat.card_congr (epimorphismsEquiv (QuotientGroup.quotientBot (G := U)))]
  calc
    _ = ∑ J : Subgroup (Perm (Fin b)), ∑ N : Ax, count N J := by
      apply Finset.sum_congr rfl
      intro J _
      change (Nat.card (Σ N : Ax, letI := N.property; Onto J (U ⧸ N.val)) : ℝ) = _
      rw [Nat.card_sigma,Nat.cast_sum]
    _ = (∑ N : Ax, ∑ J : Subgroup (Perm (Fin b)), count N J) := Finset.sum_comm
    _ = (∑ N ∈ Finset.univ.erase z, ∑ J : Subgroup (Perm (Fin b)), count N J) +
        ∑ J : Subgroup (Perm (Fin b)), count z J := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ z)]
    _ ≤ _ := by
      apply add_le_add
      · apply (Finset.sum_le_sum haxis).trans_eq
        rw [Finset.sum_const,nsmul_eq_mul]
      · simpa only [hz] using hb

/-- A pointwise epimorphism tail uses the exterior count directly. -/
theorem odd_local_action_polynomial_of_proper_quotients
    {w : ℕ} (hw : 2 ≤ w) (hew : Even w) (U : Subgroup (Perm (Fin w)))
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/8 ≤ ((w/2:ℕ):ℝ)/4-a)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin (w-1)), Function.Injective f)
    (hfull : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card {f : J →* U // Function.Surjective f} : ℝ) ≤ D*(2:ℝ)^(a*b))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  apply odd_local_action_polynomial_of_proper_quotients_and_full_moment hw hew U 0 (Nat.zero_le _)
    hD ha (by simpa only [Nat.sub_zero] using hmargin) haxes _ heven
  filter_upwards [hfull] with b hb
  apply (Finset.sum_le_sum (fun J _ => hb J)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm,Nat.add_zero]

end Erdos1162

/-- info: 'Erdos1162.odd_local_action_polynomial_of_proper_quotients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_local_action_polynomial_of_proper_quotients

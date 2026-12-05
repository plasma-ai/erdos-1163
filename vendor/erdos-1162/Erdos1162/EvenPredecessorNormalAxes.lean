module

public import Erdos1162.EvenAdditivePredecessor
public import Erdos1162.EvenPrimitivePredecessor
public import Erdos1162.OrbitQuotientCover
import all Erdos1162.EvenPrimitivePredecessor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Even forward bounds from faithful predecessor actions

For `w > 0`, a faithful action of `U ≤ S_w` on `w-1` labels gives the even-degree polynomial forward
bound for marked local action `U` (`even_local_action_polynomial_of_faithful_predecessor`). For
`w ≥ 2`, it suffices that every quotient by a nontrivial normal subgroup acts faithfully on `w-1`
labels and that epimorphisms `J → U` satisfy a summed moment bound or a uniform pointwise bound for
`J ≤ S_b` at all sufficiently large `b`, with the corresponding exponent margin
(`even_local_action_polynomial_of_proper_quotients_and_full_moment`,
`even_local_action_polynomial_of_proper_quotients`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local instance finiteNormalAxisMonoidHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private abbrev Onto (G Q : Type) [Group G] [Group Q] :=
  {f : G →* Q // Function.Surjective f}

private noncomputable def epimorphismsEquiv {G Q R : Type} [Group G] [Group Q] [Group R]
    (e : Q ≃* R) : Onto G Q ≃ Onto G R where
  toFun f := ⟨e.toMonoidHom.comp f.val,e.surjective.comp f.property⟩
  invFun f := ⟨e.symm.toMonoidHom.comp f.val,e.symm.surjective.comp f.property⟩
  left_inv f := by ext x; exact e.symm_apply_apply (f.val x)
  right_inv f := by ext x; exact e.apply_symm_apply (f.val x)

private noncomputable def epimorphismsEmbedding {G Q : Type} [Group G] [Group Q] :
    Onto G Q ↪ OrbitQuotientMap G Q where
  toFun f :=
    ⟨⟨⊥,Subgroup.normal_bot⟩,
      (epimorphismsEquiv (G := G) (QuotientGroup.quotientBot (G := Q)).symm) f⟩
  inj' _ _ h := (epimorphismsEquiv (G := G) (QuotientGroup.quotientBot (G := Q)).symm).injective
    (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

private theorem epimorphism_count_sum_le_of_perm_embedding {b v : ℕ} {Q : Type}
    [Group Q] [Finite Q] (f : Q →* Perm (Fin v)) (hf : Function.Injective f) :
    (∑ J : Subgroup (Perm (Fin b)), Nat.card (Onto J Q)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
  classical
  let V := f.range
  let e : Q ≃* V := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  let u : Fin v ↪ Fin (b+v) := Fin.castLEEmb (Nat.le_add_left _ _)
  apply (show (∑ J : Subgroup (Perm (Fin b)), Nat.card (Onto J Q)) ≤
      ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V) by
    apply Finset.sum_le_sum
    intro J _
    rw [Nat.card_congr (epimorphismsEquiv (G := J) e)]
    exact Nat.card_le_card_of_injective epimorphismsEmbedding
      (epimorphismsEmbedding (G := J) (Q := V)).injective).trans
  rw [← card_inducesLocalAction u V]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- An action with a faithful comparison on one fewer label has an
unconditional polynomial forward bound at even ambient degrees. -/
theorem even_local_action_polynomial_of_faithful_predecessor
    {w : ℕ} (hw : 0 < w) (U : Subgroup (Perm (Fin w)))
    (f : U →* Perm (Fin (w-1))) (hf : Function.Injective f) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let L := f.range
  let e : U ≃* L := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ (1*(b+1)^0)*Nat.card (OrbitQuotientMap J L) := by
    simpa only [pow_zero,mul_one,one_mul] using (orbit_quotient_maps_congr J e).le
  have hrow := subgroupFamilyRatio_le_marked_predecessor_parity hw U L
    (fun _ _ => True) (fun _ _ _ => trivial) hcomp
  obtain ⟨K,hK,hKrow⟩ := even_ambient_row_of_predecessor
    (fun m => subgroupFamilyRatio m (fun _ => True))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U))
    (fun m => familyRatio_nonneg m _) (w+0+3) (64*(1:ℝ)) (by positivity)
      (hrow.mono fun _ h => by simpa only [Nat.cast_one] using h)
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num) hKrow

/-- When each proper normal quotient has a faithful predecessor action,
only the full epimorphisms contribute to the additive error. -/
theorem even_local_action_polynomial_of_proper_quotients_and_full_moment
    {w : ℕ} (hw : 2 ≤ w) (U : Subgroup (Perm (Fin w))) (v : ℕ) (hv : v ≤ w)
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/8 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin (w-1)), Function.Injective f)
    (hfull : ∀ᶠ b : ℕ in atTop,
      (∑ J : Subgroup (Perm (Fin b)), (Nat.card {f : J →* U // Function.Surjective f} : ℝ)) ≤
        D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let Ax := {N : Subgroup U // N.Normal}
  let : Fintype Ax := Fintype.ofFinite _
  let z : Ax := ⟨⊥,Subgroup.normal_bot⟩
  let A : ℝ := (Finset.univ.erase z : Finset Ax).card
  apply even_polynomial_of_additive_predecessor_quotient_comparison hw U v hv
    (A := A) (by positivity) hD ha hmargin
  filter_upwards [hfull] with b hb
  let count (N : Ax) (J : Subgroup (Perm (Fin b))) : ℝ :=
    letI := N.property
    Nat.card (Onto J (U ⧸ N.val))
  have haxis (N : Ax) (hN : N ∈ Finset.univ.erase z) :
      (∑ J : Subgroup (Perm (Fin b)), count N J) ≤
        Nat.card (Subgroup (Perm (Fin (b+(w-1))))) := by
    let : N.val.Normal := N.property
    obtain ⟨f,hf⟩ := haxes N.val (fun he => (Finset.mem_erase.mp hN).1 (Subtype.ext he))
    unfold count
    rw [← Nat.cast_sum]
    exact_mod_cast epimorphism_count_sum_le_of_perm_embedding (b := b) f hf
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
theorem even_local_action_polynomial_of_proper_quotients
    {w : ℕ} (hw : 2 ≤ w) (U : Subgroup (Perm (Fin w)))
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/8 ≤ ((w/2:ℕ):ℝ)/4-a)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin (w-1)), Function.Injective f)
    (hfull : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card {f : J →* U // Function.Surjective f} : ℝ) ≤ D*(2:ℝ)^(a*b)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  apply even_local_action_polynomial_of_proper_quotients_and_full_moment hw U 0 (Nat.zero_le _)
    hD ha (by simpa only [Nat.sub_zero] using hmargin) haxes
  filter_upwards [hfull] with b hb
  apply (Finset.sum_le_sum (fun J _ => hb J)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm,Nat.add_zero]

end Erdos1162

/-- info: 'Erdos1162.even_local_action_polynomial_of_proper_quotients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_local_action_polynomial_of_proper_quotients

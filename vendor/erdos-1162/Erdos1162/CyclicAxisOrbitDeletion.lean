module

public import Erdos1162.CyclicOrbitDeletion
import all Erdos1162.CyclicOrbitDeletion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even forward bounds for cyclic local axes

`HasCyclicLocalAxis H u U` requires the local kernel on the marked support to be normal in `U` with
cyclic quotient. `cyclic_local_axis_even_polynomial` gives every even inverse-polynomial forward
bound for subgroups inducing a fixed local action of width at least six with such an axis.
`bounded_cyclic_axis_transitive_orbit_even_polynomial` gives the bound for groups having some
transitive orbit with cyclic quotient axis and width `6 ≤ w < W`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local instance finiteCyclicAxisMonoidHom {A B : Type} [Monoid A] [Monoid B]
    [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- The quotient through which an orbit is linked to its exterior is cyclic. -/
def HasCyclicQuotient {U : Type} [Group U] (N : Subgroup U) : Prop :=
  ∃ hN : N.Normal, letI := hN; IsCyclic (U ⧸ N)

/-- The local permutations supported on the marked orbit form a normal
subgroup whose quotient is cyclic. -/
abbrev HasCyclicLocalAxis {n w : ℕ} (H : Subgroup (Perm (Fin n))) (u : Fin w ↪ Fin n)
    (U : Subgroup (Perm (Fin w))) : Prop :=
  HasCyclicQuotient (localKernel H u U)

private abbrev CyclicAxes (U : Type) [Group U] :=
  {N : {N : Subgroup U // N.Normal} // letI := N.property; IsCyclic (U ⧸ N.val)}

private abbrev CyclicAxisQuotientMap (J U : Type) [Group J] [Group U] :=
  Σ N : CyclicAxes U, letI := N.val.property
    {f : J →* U ⧸ N.val.val // Function.Surjective f}

private theorem cyclic_axis_quotient_maps_le {b w : ℕ} (J : Subgroup (Perm (Fin b)))
    (U : Subgroup (Perm (Fin w))) :
    (Nat.card (CyclicAxisQuotientMap J U) : ℝ) ≤
      Nat.card (CyclicAxes U) * (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
  classical
  let : Fintype (CyclicAxes U) := Fintype.ofFinite _
  rw [CyclicAxisQuotientMap, Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : CyclicAxes U, (2 : ℝ) ^ ((8 / 15 : ℝ) * b) := by
      apply Finset.sum_le_sum
      intro N _
      let : N.val.val.Normal := N.val.property
      let : IsCyclic (U ⧸ N.val.val) := N.property
      exact cyclic_orbit_axis_maps_le J N.val.val
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private theorem card_induced_cyclic_axis_le {b w : ℕ} (u : Fin w ↪ Fin (b+w))
    (U : Subgroup (Perm (Fin w))) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U} ≤
        ∑ J : Subgroup (Perm (Fin b)), Nat.card (CyclicAxisQuotientMap J U) := by
  classical
  let E := (Equiv.sigmaCongrRight (fun J : Subgroup (Perm (Fin b)) =>
    orbitQuotientMapEquivFibre (L := U) J)).trans (inducedLocalActionEquiv u U)
  have he (y : Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U) :
      localKernel (E y).val u U = y.2.1.val :=
    (inducedLocalActionEquiv_localKernel u U _).trans (orbitQuotientMapEquivFibre_goursatSnd y.2)
  let Src := {H : Subgroup (Perm (Fin (b+w))) //
    InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U}
  let target (x : Src) := E.symm ⟨x.val,x.property.1⟩
  have hc (x : Src) : HasCyclicQuotient (target x).2.1.val := by
    have h := he (target x)
    change localKernel (E (E.symm ⟨x.val,x.property.1⟩)).val u U = _ at h
    rw [Equiv.apply_symm_apply] at h
    exact h ▸ x.property.2
  let mark (x : Src) : Σ J : Subgroup (Perm (Fin b)), CyclicAxisQuotientMap J U :=
    ⟨(target x).1,⟨⟨(target x).2.1,(hc x).choose_spec⟩,(target x).2.2⟩⟩
  let forget (y : Σ J : Subgroup (Perm (Fin b)), CyclicAxisQuotientMap J U) :
      Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U :=
    ⟨y.1,y.2.1.val,y.2.2⟩
  have hi : Function.Injective mark := by
    intro x y h
    have ht : target x = target y := congrArg forget h
    exact Subtype.ext (congrArg (fun H : {H // InducesLocalAction H u U} => H.val)
      (E.symm.injective ht))
  simpa only [Nat.card_sigma] using Nat.card_le_card_of_injective mark hi

/-- Point the orbit and sum over cyclic quotient axes, including when the
full local action is noncyclic. -/
private theorem card_subgroups_with_cyclic_local_axis_le {b w : ℕ}
    (U : Subgroup (Perm (Fin w))) :
    (Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U} : ℝ) ≤
      ((b+w).descFactorial w : ℝ) *
        (Nat.card (CyclicAxes U) * (2 : ℝ) ^ ((8 / 15 : ℝ) * b)) *
        Nat.card (Subgroup (Perm (Fin b))) := by
  classical
  let Src := {H : Subgroup (Perm (Fin (b+w))) //
    ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U}
  let Rows (u : Fin w ↪ Fin (b+w)) := {H : Subgroup (Perm (Fin (b+w))) //
    InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U}
  let mark (H : Src) : Σ u : Fin w ↪ Fin (b+w), Rows u :=
    ⟨H.property.choose,H.val,H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ u : Fin w ↪ Fin (b+w), Rows u => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ u, (Nat.card (Rows u) : ℝ) := by exact_mod_cast hcount
  apply hreal.trans
  let B : ℝ := Nat.card (CyclicAxes U) * (2 : ℝ) ^ ((8 / 15 : ℝ) * b)
  calc
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), ∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (CyclicAxisQuotientMap J U) : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      exact_mod_cast card_induced_cyclic_axis_le u U
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), ∑ _ : Subgroup (Perm (Fin b)), B :=
      Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun J _ => cyclic_axis_quotient_maps_le J U))
    _ = _ := by
      simp only [B, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [Nat.card_eq_fintype_card (α := Fin w ↪ Fin (b+w)),
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      ring

/-- A cyclic quotient across a fixed marked orbit of width at least six
gives an even-degree polynomial forward row. -/
theorem cyclic_local_axis_even_polynomial {w : ℕ} (hw : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U) := by
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U
  let D : ℝ := Nat.card (CyclicAxes U)
  have hwR : (3 : ℝ) ≤ (w / 2 : ℕ) := by
    exact_mod_cast (show 3 ≤ w / 2 by omega)
  obtain ⟨K,hK,hrow⟩ := strict_width_cold_budget w D (8 / 15)
    (by dsimp [D]; positivity) (by linarith)
  have hrec : ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+w) (P (b+w)) ≤
      K*(2:ℝ)^(-(1/64:ℝ)*b)*subgroupFamilyRatio b (fun _ => True) := by
    filter_upwards [hrow] with b hb
    have hexp : (2:ℝ)^(-((((w/2:ℕ):ℝ)/4-8/15)/2)*b) ≤
        (2:ℝ)^(-(1/64:ℝ)*b) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith
    rw [show subgroupFamilyRatio b (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin b))) : ℝ)/subgroupCountBenchmark b by
        simp [subgroupFamilyRatio]]
    apply (div_le_div_of_nonneg_right
      (card_subgroups_with_cyclic_local_axis_le U) (subgroupCountBenchmark_pos _).le).trans
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))
  intro k
  refine ⟨K*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hrec, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 1 k (show (0 : ℝ) < 1/128 by norm_num)]
    with n hn hsize hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  have hnb : b+w = n := by dsimp [b]; omega
  have hbn : b < n+1 := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hsum : subgroupFamilyRatio b (fun _ => True) ≤ evenForwardSum n :=
    (Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr hbn)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hhalf : (2:ℝ)^(-((1/128:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply hpoly.trans
    simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf
  change subgroupFamilyRatio (b+w) (P (b+w)) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

/-- A transitive local action with cyclic actual quotient axis of width w. -/
def HasCyclicAxisTransitiveOrbit {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin w)), IsPretransitive U (Fin w) ∧
    ∃ u, InducesLocalAction H u U ∧ HasCyclicLocalAxis H u U

/-- Count all marked transitive orbits with cyclic actual quotient axes
whose widths belong to the fixed interval. -/
theorem bounded_cyclic_axis_transitive_orbit_even_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H) := by
  let T := Σ w : {w : Fin W // 6 ≤ w.val}, Subgroup (Perm (Fin w.val.val))
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalAction H u t.2 ∧ HasCyclicLocalAxis H u t.2
  have hrows := even_family_polynomial_exists_finite P
    (fun t => cyclic_local_axis_even_polynomial t.1.property t.2)
  apply hrows.mono
  intro n _ H hH
  obtain ⟨w,hw,hW,U,_,u,hu,hc⟩ := hH
  exact ⟨⟨⟨⟨w,hW⟩,hw⟩,U⟩,u,hu,hc⟩

end Erdos1162

/-- info: 'Erdos1162.bounded_cyclic_axis_transitive_orbit_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_cyclic_axis_transitive_orbit_even_polynomial

module

public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.BinaryFixedWordNormalF32
public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.MarkedExteriorHotTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact eight-point axes from cold epimorphism counts

On fixed labels, a subgroup of `S_{b+w}` inducing the local action `U` with local kernel `N` is
determined by its exterior and its epimorphism onto `U ⧸ N`, which bounds the count of such
subgroups. `exact_axis_even_polynomial_of_cold_epimorphisms` combines this with the binary character
hot tail: for an eight-point `U`, if every exterior `J` that is not `BinaryCharacterHotExterior 2 J`
has at most `D·2^{(153/200)b}` epimorphisms onto `U ⧸ N`, the family with local kernel `N` satisfies
`EvenFamilyPolynomialForwardBound`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local instance finiteExactAxisHom {A B : Type*} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

private def ExactAxisOver {b w : ℕ} (U : Subgroup (Perm (Fin w))) (N : Subgroup U)
    (P : Subgroup (Perm (Fin b)) → Prop) (H : Subgroup (Perm (Fin (b+w)))) : Prop :=
  ∃ u, ∃ hu : InducesLocalAction H u U,
    localKernel H u U = N ∧ P (inducedExterior u U ⟨H,hu⟩)

/-- On fixed labels, the subgroup is determined by its exterior and its
epimorphism to the specified local quotient. -/
private theorem card_inducesLocalAction_exact_axis_over_le {b w : ℕ}
    (u : Fin w ↪ Fin (b+w)) (U : Subgroup (Perm (Fin w))) (N : Subgroup U) [N.Normal]
    (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H : {H // InducesLocalAction H u U} //
      localKernel H.val u U = N ∧ P (inducedExterior u U H)} ≤
        ∑ J ∈ @Finset.univ {J : Subgroup (Perm (Fin b)) // P J} (Fintype.ofFinite _),
          Nat.card {f : J.val →* U ⧸ N // Function.Surjective f} := by
  classical
  let E := (Equiv.sigmaCongrRight (fun J : Subgroup (Perm (Fin b)) =>
    orbitQuotientMapEquivFibre (L := U) J)).trans (inducedLocalActionEquiv u U)
  let Src := {H : {H // InducesLocalAction H u U} //
    localKernel H.val u U = N ∧ P (inducedExterior u U H)}
  let Dst := Σ J : {J : Subgroup (Perm (Fin b)) // P J},
    {f : J.val →* U ⧸ N // Function.Surjective f}
  let code (x : Dst) := E ⟨x.1.val,⟨N,inferInstance⟩,x.2⟩
  have haxis (y : Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U) :
      localKernel (E y).val u U = y.2.1.val :=
    (inducedLocalActionEquiv_localKernel u U _).trans (orbitQuotientMapEquivFibre_goursatSnd y.2)
  have hext (y : Σ J : Subgroup (Perm (Fin b)), OrbitQuotientMap J U) :
      inducedExterior u U (E y) = y.1 := by
    simp only [inducedExterior,E,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  have hsurv (x : Src) : ∃ y : Dst, code y = x.val := by
    rcases hdec : E.symm x.val with ⟨J,⟨M,hM⟩,f⟩
    have he : E ⟨J,⟨M,hM⟩,f⟩ = x.val := by
      rw [← hdec]
      exact E.apply_symm_apply _
    have hn := x.property.1
    have hp := x.property.2
    rw [← he,haxis] at hn
    rw [← he,hext] at hp
    change M = N at hn
    subst M
    exact ⟨⟨⟨J,hp⟩,f⟩,he⟩
  let enc (x : Src) : Dst := (hsurv x).choose
  have hi : Function.Injective enc := by
    intro x y h
    exact Subtype.ext ((hsurv x).choose_spec.symm.trans ((congrArg code h).trans (hsurv y).choose_spec))
  let : Fintype {J : Subgroup (Perm (Fin b)) // P J} := Fintype.ofFinite _
  simpa only [Dst,Nat.card_sigma] using Nat.card_le_card_of_injective enc hi

private theorem card_exact_axis_over_le {b w : ℕ} (U : Subgroup (Perm (Fin w)))
    (N : Subgroup U) [N.Normal] (P : Subgroup (Perm (Fin b)) → Prop) {C : ℝ} (hC : 0 ≤ C)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)), P J →
      (Nat.card {f : J →* U ⧸ N // Function.Surjective f}:ℝ) ≤ C) :
    (Nat.card {H // ExactAxisOver U N P H}:ℝ) ≤
      ((b+w).descFactorial w:ℝ) * (C * Nat.card (Subgroup (Perm (Fin b)))) := by
  classical
  let Exteriors := {J : Subgroup (Perm (Fin b)) // P J}
  let : Fintype Exteriors := Fintype.ofFinite _
  let Src := {H // ExactAxisOver U N P H}
  let Rows (u : Fin w ↪ Fin (b+w)) := {H : {H // InducesLocalAction H u U} //
    localKernel H.val u U = N ∧ P (inducedExterior u U H)}
  let mark (x : Src) : Σ u : Fin w ↪ Fin (b+w), Rows u :=
    ⟨x.property.choose,⟨x.val,x.property.choose_spec.choose⟩,x.property.choose_spec.choose_spec⟩
  have hc := Nat.card_le_card_of_injective mark (fun _ _ h => Subtype.ext
    (congrArg (fun y : Σ u : Fin w ↪ Fin (b+w), Rows u => y.2.val.val) h))
  rw [Nat.card_sigma] at hc
  have hreal : (Nat.card Src:ℝ) ≤ ∑ u, (Nat.card (Rows u):ℝ) := by exact_mod_cast hc
  have hexteriors : (Nat.card Exteriors:ℝ) ≤ Nat.card (Subgroup (Perm (Fin b))) := by
    exact_mod_cast Nat.card_le_card_of_injective (fun J : Exteriors => J.val) Subtype.val_injective
  apply hreal.trans
  calc
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), C * Nat.card (Subgroup (Perm (Fin b))) := by
      apply Finset.sum_le_sum
      intro u _
      have hf : (Nat.card (Rows u):ℝ) ≤ ∑ J : Exteriors,
          (Nat.card {f : J.val →* U ⧸ N // Function.Surjective f}:ℝ) := by
        exact_mod_cast card_inducesLocalAction_exact_axis_over_le u U N P
      apply hf.trans
      calc
        _ ≤ ∑ _ : Exteriors, C := Finset.sum_le_sum (fun J _ => hcomp J.val J.property)
        _ = C * Nat.card Exteriors := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hexteriors hC
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,
        Fintype.card_fin,Fintype.card_fin]

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

/-- The cold epimorphism price on the specified eight-point quotient, combined
with the binary character tail, gives all even forward polynomial bounds. -/
theorem exact_axis_even_polynomial_of_cold_epimorphisms (U : Subgroup (Perm (Fin 8)))
    (N : Subgroup U) [N.Normal] (D : ℝ) (hD : 0 ≤ D)
    (hcold : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), ¬ BinaryCharacterHotExterior 2 J →
      (Nat.card {f : J →* U ⧸ N // Function.Surjective f}:ℝ) ≤ D*(2:ℝ)^((153/200:ℝ)*b)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N) := by
  let Hot (b : ℕ) (J : Subgroup (Perm (Fin b))) := BinaryCharacterHotExterior 2 J
  let Cold (b : ℕ) := ExactAxisOver U N (fun J => ¬ Hot b J)
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u U ∧ localKernel H u U = N
  have hhot := marked_hot_ratio_eventually U Hot (binary_character_hot_exterior_card_eventually 2 ordinary_coarse_count)
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 8 D (153/200) hD (by norm_num)
  have hrow : ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+8) (P (b+8)) ≤
      (K+2)*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio b := by
    filter_upwards [hbudget,hhot] with b hbudget hhot
    have hcount := card_exact_axis_over_le U N (fun J => ¬ Hot b J)
      (C := D*(2:ℝ)^((153/200:ℝ)*b)) (by positivity) (hcold b)
    have hmargin : -((((8/2:ℕ):ℝ)/4-153/200)/2) = -(47/400:ℝ) := by norm_num
    have hc : subgroupFamilyRatio (b+8) (Cold b) ≤ K*(2:ℝ)^(-(47/400:ℝ)*b)*ordinaryRatio b :=
      (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans
        (by simpa only [hmargin,mul_assoc] using hbudget)
    have hdecay : (2:ℝ)^(-(47/400:ℝ)*b) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [Nat.cast_nonneg (α := ℝ) b]
    have hcold' := hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay hK)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))
    have hcover (H : Subgroup (Perm (Fin (b+8)))) : P (b+8) H ∧ ¬ Cold b H → MarkedLocalActionOver U (Hot b) H := by
      rintro ⟨⟨u,hu,hn⟩,hnot⟩
      refine ⟨u,hu,?_⟩
      by_contra hh
      exact hnot ⟨u,hu,hn,hh⟩
    rw [← familyRatio_split (b+8) (P (b+8)) (Cold b)]
    calc
      _ ≤ K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio b+2*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio b := by
        exact add_le_add ((familyRatio_mono _ (fun _ h => h.2)).trans hcold')
          ((familyRatio_mono _ hcover).trans hhot)
      _ = _ := by ring
  intro k
  refine ⟨(K+2)*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 8).eventually hrow,eventually_ge_atTop 16,
    eventually_shifted_pow_le_mul_two_rpow 1 k (by norm_num : 0 < (1/128:ℝ))]
    with n hn hsize hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-8
  have hnb : b+8 = n := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hsum : ordinaryRatio b ≤ evenForwardSum n := by
    rw [← show subgroupFamilyRatio b (fun _ => True) = ordinaryRatio b by simp [subgroupFamilyRatio]]
    exact (Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by dsimp [b]; omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hhalf : (2:ℝ)^(-((1/128:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hpoly.trans (by simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf)
  change subgroupFamilyRatio (b+8) (P (b+8)) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) (by positivity)) hsum
    (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le) (by positivity)

/-- info: 'Erdos1162.exact_axis_even_polynomial_of_cold_epimorphisms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_axis_even_polynomial_of_cold_epimorphisms

end Erdos1162

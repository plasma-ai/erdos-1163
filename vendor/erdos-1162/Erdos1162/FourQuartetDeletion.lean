module

public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.FourQuartetColdComparison
public import Erdos1162.MinimalBlock
public import Erdos1162.SmallOrbitDeletion

/-!
# Forward row for four-quartet orbits from comparisons

Defines `FourQuartetLocalAction`, a transitive sixteen-point group with four minimal blocks of four
points, and `HasFourQuartetOrbit`. Under the coarse count `|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` eventually
for every `δ > 0`, a `FourQuartetCharacterComparison` for `U` bounds, for all large `n`, the family
ratio of subgroups inducing `U` by `K·2^{-n/256}/n` times the sum of earlier total ratios
(`four_quartet_forward_row_of_comparison`), combining the cold comparison with the binary hot tail.
Assuming such a comparison for every four-quartet local action,
`four_quartet_recurrence_of_comparison` gives the same bound for `HasFourQuartetOrbit`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

local notation "totalRatio" => fun n : ℕ =>
  subgroupFamilyRatio n (fun _ => True)

private theorem marked_hot_count_le (b : ℕ) (U : Subgroup (Perm (Fin 16))) :
    Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
      BinaryCharacterHotExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)} ≤
      (b+16).descFactorial 16*(2^(Nat.card U*(b+2*Nat.card U))*
        Nat.card {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior (Nat.card U) J}) := by
  classical
  let d := Nat.card U
  let Hot := {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior d J}
  let : Fintype Hot := Fintype.ofFinite _
  have hU : Nat.card U ≤ 2^d := (show d < 2^d from Nat.lt_two_pow_self).le
  have hsum : (∑ J : Hot, Nat.card (OrbitQuotientMap J.val U)) ≤
      2^(d*(b+2*d))*Nat.card Hot := by
    calc
      _ ≤ ∑ _ : Hot, 2^(d*(b+2*d)) :=
        Finset.sum_le_sum (fun J _ => small_orbit_quotient_maps_le J.val U hU)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
        simp only [Nat.cast_id,mul_comm]
  exact (card_subgroups_with_local_action_over_le_sum b 16 U (BinaryCharacterHotExterior d)).trans
    (Nat.mul_le_mul_left _ hsum)

/-- The hot weighted tail is small after dividing by the actual benchmark. -/
private theorem marked_hot_ratio_eventually (U : Subgroup (Perm (Fin 16)))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∀ᶠ b : ℕ in atTop, subgroupFamilyRatio (b+16) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
      BinaryCharacterHotExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)) ≤
      2*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio b := by
  let d := Nat.card U
  obtain ⟨ε,hε,hhot⟩ := binary_character_hot_exterior_card_eventually d hcoarse
  let e := min (ε/4) (1/64)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ ε/4 := min_le_left _ _
  have he₂ : e ≤ 1/64 := min_le_right _ _
  have hlo : ∀ᶠ b : ℕ in atTop, (1/2:ℝ) ≤ ordinaryRatio b := by
    filter_upwards [subgroup_count_lower (1/2) (by norm_num)] with b hb
    apply (le_div_iff₀ (subgroupCountBenchmark_pos b)).mpr
    rw [← card_configuration_eq_benchmark]
    simpa only [show (1-1/2:ℝ)=1/2 by norm_num] using hb
  filter_upwards [hhot,strict_width_quadratic_expense 16 0 ((2:ℝ)^(2*d*d)) d e (by positivity) he,
    (tendsto_add_atTop_nat 16).eventually (subgroupCountBenchmark_eventually_ge_quadratic he),
    hlo,eventually_ge_atTop ⌈(1/64:ℝ)/e⌉₊] with b hhot hbudget hbench hlo hb
  let Hot := {J : Subgroup (Perm (Fin b)) // BinaryCharacterHotExterior d J}
  have hpow : (2:ℝ)^(d*(b+2*d)) = (2:ℝ)^(2*d*d)*(2:ℝ)^((d:ℝ)*b) := by
    rw [show d*(b+2*d) = 2*d*d+d*b by ring,pow_add]
    congr 1
    rw [← Real.rpow_natCast,Nat.cast_mul]
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        BinaryCharacterHotExterior d (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+16).descFactorial 16:ℝ)*(2:ℝ)^(d*(b+2*d))*Nat.card Hot := by
    have hh := (Nat.cast_le.mpr (marked_hot_count_le b U) :
      (Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        BinaryCharacterHotExterior d (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      (((b+16).descFactorial 16*(2^(d*(b+2*d))*Nat.card Hot):ℕ):ℝ))
    push_cast at hh
    simpa only [mul_assoc] using hh
  have hexpense : ((b+16).descFactorial 16:ℝ)*(2:ℝ)^(d*(b+2*d)) ≤ (2:ℝ)^(e*(b:ℝ)^2) := by
    rw [hpow]
    simpa only [pow_zero,mul_one,mul_assoc] using hbudget
  have hdegree : (b:ℝ)^2 ≤ ((b+16:ℕ):ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_right b 16) 2
  have hscale : (1/16-e)*(b:ℝ)^2 ≤ (1/16-e)*((b+16:ℕ):ℝ)^2 :=
    mul_le_mul_of_nonneg_left hdegree (by linarith only [he₂])
  have hres : (4*e)*(b:ℝ)^2 ≤ ε*(b:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by linarith only [he₁]) (by positivity)
  have hquad : subgroupFamilyRatio (b+16) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
      BinaryCharacterHotExterior d (inducedExterior u U ⟨H,hu⟩)) ≤ (2:ℝ)^(-e*(b:ℝ)^2) := by
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos _)).mpr
    calc
      _ ≤ (2:ℝ)^(e*(b:ℝ)^2)*(2:ℝ)^((1/16-ε)*(b:ℝ)^2) := hmark.trans
        (mul_le_mul hexpense hhot (by positivity) (by positivity))
      _ ≤ (2:ℝ)^(-e*(b:ℝ)^2)*(2:ℝ)^((1/16-e)*((b+16:ℕ):ℝ)^2) := by
        rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [hscale,hres,mul_nonneg he.le (sq_nonneg (b:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbench (by positivity)
  have hcmp : (1/64:ℝ)/e ≤ (b:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hb)
  have hlin := (div_le_iff₀ he).mp hcmp
  have hexp : (2:ℝ)^(-e*(b:ℝ)^2) ≤ (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg (α := ℝ) b)]
  have h := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2*(2:ℝ)^(-(1/64:ℝ)*b))
  exact (hquad.trans hexp).trans (by nlinarith only [h])

/-- A literal transitive sixteen-point action admits four minimal blocks of
four points. -/
@[expose] def FourQuartetLocalAction (U : Subgroup (Perm (Fin 16))) : Prop :=
  ∃ (h : IsPretransitive U (Fin 16)) (x : Fin 16),
    letI := h
    ∃ B : Set (Fin 16), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 4

/-- The subgroup induces a four-quartet action on a marked orbit. -/
@[expose] def HasFourQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, FourQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

/-- The three per-action comparisons give the exponential forward row under
the ordinary coarse subgroup estimate. -/
theorem four_quartet_forward_row_of_comparison (U : Subgroup (Perm (Fin 16)))
    (hcomp : FourQuartetCharacterComparison U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨v,hv,K,hK,hcold⟩ := four_quartet_cold_marked_comparison U hcomp
  have hhot := marked_hot_ratio_eventually U hcoarse
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat 16).eventually hcold, (tendsto_sub_atTop_nat 16).eventually hhot,
    eventually_ge_atTop 32,
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hcold hhot hn hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-16
  let P (H : Subgroup (Perm (Fin (b+16)))) := ∃ u, InducesLocalAction H u U
  let Cold (H : Subgroup (Perm (Fin (b+16)))) := ∃ u, ∃ hu : InducesLocalAction H u U,
    FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)
  let Hot (H : Subgroup (Perm (Fin (b+16)))) := ∃ u, ∃ hu : InducesLocalAction H u U,
    BinaryCharacterHotExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)
  have hcount : subgroupFamilyRatio (b+16) P ≤
      K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+v)+2*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio b := by
    have hcover (H : Subgroup (Perm (Fin (b+16)))) : P H ∧ ¬ Cold H → Hot H := by
      rintro ⟨⟨u,hu⟩,hnot⟩
      refine ⟨u,hu,?_⟩
      rw [BinaryCharacterHotExterior]
      by_contra hh
      refine hnot ⟨u,hu,?_⟩
      rw [FourQuartetColdExterior]
      exact fun F hF hi => not_lt.mp fun hx => hh ⟨F,hF,hi,hx⟩
    rw [← familyRatio_split (b+16) P Cold]
    exact add_le_add ((familyRatio_mono _ (fun _ h => h.2)).trans hcold)
      ((familyRatio_mono _ hcover).trans hhot)
  have hnb : b+16 = n := by dsimp [b]; omega
  have hbn : b < n := by omega
  have hvn : b+v < n := by omega
  have hb : n ≤ 2*b := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum (m : ℕ) (hm : m < n) : ordinaryRatio m ≤ ∑ i ∈ Finset.range n, totalRatio i := by
    have he : ordinaryRatio m = totalRatio m := by simp [subgroupFamilyRatio]
    rw [he]
    exact Finset.single_le_sum (f := totalRatio) (fun i _ => familyRatio_nonneg i _)
      (Finset.mem_range.mpr hm)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hnpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  have hbound (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hm : m < n) :
      C*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio m ≤
        C*((2:ℝ)^(-(1/256:ℝ)*n)/n)*∑ i ∈ Finset.range n, totalRatio i :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hC) (hsum m hm)
      (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le) (by positivity)
  unfold P at hcount
  rw [hnb] at hcount
  apply hcount.trans
  calc
    _ ≤ _ := add_le_add (hbound K hK (b+v) hvn) (hbound 2 (by norm_num) b hbn)
    _ = _ := by ring

/-- Sum the four-quartet forward rows over the finite menu of literal local
actions. -/
theorem four_quartet_recurrence_of_comparison
    (hcomp : ∀ U : Subgroup (Perm (Fin 16)), FourQuartetLocalAction U → FourQuartetCharacterComparison U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasFourQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 16)) // FourQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => four_quartet_forward_row_of_comparison t.val (hcomp t.val t.property) hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasFourQuartetOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

/-- info: 'Erdos1162.four_quartet_recurrence_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_quartet_recurrence_of_comparison

end Erdos1162

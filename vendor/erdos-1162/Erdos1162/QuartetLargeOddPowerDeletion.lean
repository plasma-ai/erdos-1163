module

public import Erdos1162.QuartetTranslationInducedSeparating
public import Erdos1162.QuartetTernaryInducedSeparating
public import Erdos1162.QuartetCharacterCountOfSeparation
public import Erdos1162.ModularInducedGenerators
public import Erdos1162.InducedRepresentationGenerators
public import Erdos1162.JointCharacterBudget
public import Erdos1162.MultiplicativeShortOrbitComparison
public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.OddZeroDefectPredecessorBudget
import all Erdos1162.CyclicOrbitDeletion
import all Erdos1162.FiveActionDeletion
import Erdos1162.InducedPrimaryDivisorCapacity
import Erdos1162.MiddleLevelBinomial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Deletion of quartet systems with a large odd prime-power divisor

Let `U` be transitive with a minimal four-point block whose number of translates has an odd
prime-power divisor `q^e ≥ 5`. Then `quartet_large_odd_power_local_forward_row` eventually bounds
the family ratio of subgroups inducing `U` by `K·2^(-n/256)/n` times the sum of the earlier total
ratios. At each fixed orbit cutoff, `bounded_quartet_large_odd_power_forward_bounds` gives even and
odd polynomial forward bounds for subgroups having such a marked orbit.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

private theorem uniform_bound_of_le {A V : Type} [Group A] [AddCommGroup V] {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) V] {ρ : Representation (ZMod p) A V} {a b : ℕ}
    (h : SubrepresentationsGeneratedByAtMost ρ a) (hab : a ≤ b) :
    SubrepresentationsGeneratedByAtMost ρ b := by
  intro M
  obtain ⟨v,hv⟩ := h M
  exact GeneratedByAtMost.of_card_le v (by simpa using hab) hv

private theorem coprime_sylow_uniform_of_index_divisor {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {A V : Type} [Group A] [Finite A] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (hqp : q ≠ p) (H : Subgroup A)
    (τ : Representation (ZMod p) H V) {e : ℕ} (hd : q^e ∣ H.index) :
    SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype τ)
      (Module.finrank (ZMod p) V * H.index / q^e) :=
  SubrepresentationsGeneratedByAtMost.ind_finrank_mul_index_div_pow hqp.symm H τ hd

private theorem quartet_joint_character_maps_le {w v s : ℕ}
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v))) (D r₂ r₃ : ℕ)
    (h₂ : (r₂:ℝ) ≤ (2/5:ℝ)*s) (h₃ : (r₃:ℝ) ≤ (2/5:ℝ)*s)
    (hcomp : ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
          Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^r₂*M₃^r₃*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        K*(2:ℝ)^((16/75:ℝ)*s*b)*Nat.card (OrbitQuotientMap J V) := by
  let d := Nat.card U
  let C : ℕ := (2^d)^r₂*(3^d)^r₃
  let m := max r₂ r₃
  refine ⟨((D*C:ℕ):ℝ),by positivity,fun b J => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hchar,hM₂,hM₃,hA₂,hA₃,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  have hweight : M₂^r₂*M₃^r₃ ≤ C*(A₂*A₃)^m := by
    calc
      _ ≤ (2^d*A₂)^r₂*(3^d*A₃)^r₃ :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hM₂ _) (Nat.pow_le_pow_left hM₃ _)
      _ = C*(A₂^r₂*A₃^r₃) := by simp only [C,mul_pow]; ac_rfl
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.pow_le_pow_right hA₂ (le_max_left _ _)) (Nat.pow_le_pow_right hA₃ (le_max_right _ _)))
  have hraw : Nat.card (OrbitQuotientMap J U) ≤
      (D*C)*(A₂*A₃)^m*Nat.card (OrbitQuotientMap J V) := by
    apply (hcomp b M₂ M₃ J hchar).trans
    simpa only [mul_assoc] using (Nat.mul_le_mul_right (Nat.card (OrbitQuotientMap J V))
      (Nat.mul_le_mul_left D hweight))
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D*C:ℕ):ℝ)*((A₂*A₃:ℕ):ℝ)^m*Nat.card (OrbitQuotientMap J V) := by exact_mod_cast hraw
  have hm : (m:ℝ) ≤ (2/5:ℝ)*s := by
    simpa only [m,Nat.cast_max,max_le_iff] using And.intro h₂ h₃
  have hpower : ((A₂*A₃:ℕ):ℝ)^m ≤ (2:ℝ)^((16/75:ℝ)*s*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^m := by
        exact pow_le_pow_left₀ (by positivity) (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) m
      _ = (2:ℝ)^((8/15:ℝ)*b*m) := by rw [← Real.rpow_mul_natCast (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        nlinarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) b)])
  exact hreal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by positivity)) (by positivity))

set_option maxHeartbeats 850000 in
/-- A large odd divisor of the original quartet block count gives a strict
local comparison to the genuine sign action on two labels per block. -/
theorem quartet_large_odd_power_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (q e : ℕ) (hq : q.Prime) (hq₂ : q ≠ 2) (hq5 : 5 ≤ q^e) (hd : q^e ∣ Nat.card (blockSystem U B)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let s := Nat.card (blockSystem U B)
  let τ := quartetPairingWreath U hB hsize
  let σ := Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let π := QuotientGroup.mk' ((WreathProduct.map σ).comp τ).ker
  let r₂ := 2*s/q^e
  have hs : 5 ≤ s := hq5.trans (Nat.le_of_dvd Nat.card_pos hd)
  have hprice₂ : (r₂:ℝ) ≤ (2/5:ℝ)*s := by
    have h : r₂*5 ≤ 2*s := (Nat.mul_le_mul_left r₂ hq5).trans (Nat.div_mul_le_self _ _)
    have hc : (r₂:ℝ)*5 ≤ 2*(s:ℝ) := by exact_mod_cast h
    linarith
  have hbinary := quartet_translation_separates_of_induced_bound U hB hsize (n := r₂) (by
    intro V _ _ _ H ρ hindex hdim
    have h := coprime_sylow_uniform_of_index_divisor hq₂ H ρ (hindex.symm ▸ hd)
    simpa only [r₂,hdim,hindex] using h)
  have hternary : ∃ r₃ : ℕ, (r₃:ℝ) ≤ (2/5:ℝ)*s ∧
      OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod 3)) r₃ := by
    by_cases hq₃ : q = 3
    · have he : 2 ≤ e := by
        by_contra! h
        interval_cases e <;> norm_num [hq₃] at hq5
      have h9 : 3^2 ∣ s := (pow_dvd_pow 3 he).trans (by simpa only [hq₃] using hd)
      let r₃ := 3*s/8
      have hcap : (r₃:ℝ) ≤ (2/5:ℝ)*s := by
        have h : r₃*8 ≤ 3*s := Nat.div_mul_le_self _ _
        have hR : (r₃:ℝ)*8 ≤ 3*(s:ℝ) := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α := ℝ) s]
      refine ⟨r₃,hcap,quartet_ternary_separates_of_induced_bound U hB hsize ?_⟩
      intro V _ _ _ H ρ hindex hdim
      have hval : 2 ≤ H.index.factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization H.index_ne_zero_of_finite).mp (hindex.symm ▸ h9)
      obtain ⟨j,hj,hcapj⟩ := induced_primary_sylow_uniform_with_width H ρ hval
        (numerator := 3) (denominator := 8) (fun k hk => by
          exact_mod_cast (show (8:ℝ)*Grid.middleLevelNumber 3 k ≤ 3*(3:ℝ)^k by
            linarith only [Grid.middleLevelNumber_three_le hk]))
      rw [hindex,hdim,one_mul,mul_comm 8] at hcapj
      exact uniform_bound_of_le hj ((Nat.le_div_iff_mul_le (by norm_num)).mpr hcapj)
    · let r₃ := s/q^e
      have hcap : (r₃:ℝ) ≤ (2/5:ℝ)*s := by
        have h : r₃*5 ≤ s := (Nat.mul_le_mul_left r₃ hq5).trans (Nat.div_mul_le_self _ _)
        have hR : (r₃:ℝ)*5 ≤ (s:ℝ) := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α := ℝ) s]
      refine ⟨r₃,hcap,quartet_ternary_separates_of_induced_bound U hB hsize ?_⟩
      intro V _ _ _ H ρ hindex hdim
      have h := coprime_sylow_uniform_of_index_divisor hq₃ H ρ (hindex.symm ▸ hd)
      simpa only [r₃,hdim,hindex,one_mul] using h
  obtain ⟨r₃,hprice₃,hternary⟩ := hternary
  obtain ⟨V,D,hc⟩ := quartet_character_count_of_two_separates U hB hsize
    (quartetSignPermutation U hB hsize (v := 2*s) rfl)
    (quartetSignPermutation_injective U hB hsize rfl) hbinary hternary
  obtain ⟨K,hK,hcmp⟩ := quartet_joint_character_maps_le U V D r₂ r₃ hprice₂ hprice₃ hc
  have hw : 4*s = w := by simpa only [hsize,Nat.card_fin,s] using hB.card_mul_card_blockSystem
  have hg : (w-2*s)/2 = s := by omega
  apply multiplicative_short_orbit_comparison_forward_row (show 2*s < w by omega) U V K
    ((16/75:ℝ)*s) hK (by positivity) _ hcmp
  rw [hg]
  have hsr : (5:ℝ) ≤ s := by exact_mod_cast hs
  linarith

/-- An original quartet system whose number of blocks has a large odd
prime-power divisor. -/
def QuartetLargeOddPowerAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧
      ∃ q e : ℕ, q.Prime ∧ q ≠ 2 ∧ 5 ≤ q^e ∧ q^e ∣ Nat.card (blockSystem U B)

/-- The eligible quartet system occurs on an actual marked orbit. -/
def HasQuartetLargeOddPowerOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ) (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n),
    QuartetLargeOddPowerAction U ∧ InducesLocalAction H u U

/-- The original quartet actions with a large odd prime-power divisor
satisfy both parity forward bounds at any actual orbit cutoff. -/
theorem bounded_quartet_large_odd_power_forward_bounds (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧ HasQuartetLargeOddPowerOrbit H) ∧
      OddFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧ HasQuartetLargeOddPowerOrbit H) := by
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // QuartetLargeOddPowerAction U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) ∧ OddFamilyPolynomialForwardBound (P t) := by
    obtain ⟨ht,x,B,hB,hsize,q,e,hq,hq₂,hq5,hd⟩ := t.2.property
    let := ht
    obtain ⟨K,hK,h⟩ := quartet_large_odd_power_local_forward_row t.2.val hB hsize q e hq hq₂ hq5 hd
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
      (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
      exponential_average_odd_polynomial hK (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩
  have hmark (n : ℕ) (H : Subgroup (Perm (Fin n)))
      (h : HasOrbitCutoff W H ∧ HasQuartetLargeOddPowerOrbit H) : ∃ t, P t n H := by
    obtain ⟨hC,w,U,u,hU,hu⟩ := h
    have hw : w < W := by
      obtain ⟨ht,x,_⟩ := hU
      exact induced_transitive_width_lt_cutoff u x hu ht hC
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  exact ⟨(even_family_polynomial_exists_finite P (fun t => (hrow t).1)).mono (fun n _ => hmark n),
    (odd_family_polynomial_exists_finite P (fun t => (hrow t).2)).mono (fun n _ => hmark n)⟩

end Erdos1162

/-- info: 'Erdos1162.quartet_large_odd_power_local_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.quartet_large_odd_power_local_forward_row

/-- info: 'Erdos1162.bounded_quartet_large_odd_power_forward_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_quartet_large_odd_power_forward_bounds

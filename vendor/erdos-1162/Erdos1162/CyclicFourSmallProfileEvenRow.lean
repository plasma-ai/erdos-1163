module

public import Erdos1162.CyclicFourSmallProfileNumerics
public import Erdos1162.CriticalCyclicFourOrbitCover
public import Erdos1162.MixedEvenCriticalProfileCount
public import Erdos1162.EvenRemainderAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even forward row for small cyclic-four packets over critical orbits

`HasSmallRealizedMixedEvenCriticalProfile H` requires a mixed critical realization with a nonempty
cyclic-four packet below the large-packet cutoff. For every natural number `k`,
`small_mixed_evenCriticalProfile_polynomial` bounds its family ratio by `128/(n + 1)^k` for all
sufficiently large `n`. `small_mixed_evenCriticalProfile_even_polynomial` gives the even forward
bound, which `small_cyclicFour_or_evenCritical_cover_even_polynomial` extends to cyclic-four and
even critical covers outside the purely critical family and without a large packet.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators Classical

namespace Erdos1162

/-- A labelled mixed critical profile with a nonempty cyclic-four packet
below the large-packet cutoff. -/
def HasSmallRealizedMixedEvenCriticalProfile {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a < 64*(Nat.log 2 n+1) ∧
    ∃ (r : ℕ) (e : 2*r+4*a = n),
      HasRealizedMixedEvenCriticalProfile r a ((subgroupDegreeEquiv e).symm H)

private def smallMixedProfileAt (n a : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  0 < a ∧ a < 64*(Nat.log 2 n+1) ∧ ∃ (r : ℕ) (e : 2*r+4*a = n),
    HasRealizedMixedEvenCriticalProfile r a ((subgroupDegreeEquiv e).symm H)

private theorem smallMixedProfileAt_ratio_le {n a : ℕ} :
    subgroupFamilyRatio n (smallMixedProfileAt n a) ≤
      128*((n : ℝ)+1)^2*(2*((n : ℝ)+1))^(2*a+1)*
        (Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) : ℝ)*
        (2 : ℝ)^(92-(n : ℝ)/4) := by
  classical
  by_cases h : 0 < a ∧ a < 64*(Nat.log 2 n+1) ∧ ∃ r, 2*r+4*a = n
  · obtain ⟨ha,_,r,he⟩ := h
    let e := subgroupDegreeEquiv he
    let P := {H // smallMixedProfileAt n a H}
    let Q := {H // HasRealizedMixedEvenCriticalProfile r a H}
    have hQ (H : P) : HasRealizedMixedEvenCriticalProfile r a (e.symm H.val) := by
      obtain ⟨_,_,b,hb,Hq⟩ := H.property
      have hr : b = r := by omega
      subst b
      exact Hq
    let code (H : P) : Q := ⟨e.symm H.val,hQ H⟩
    have hi : Function.Injective code := fun _ _ h => Subtype.ext
      (e.symm.injective (congrArg (fun z : Q => z.val) h))
    have hh := realized_mixedEvenCriticalProfile_ratio_le (r := r) ha
    rw [subgroupFamilyRatio] at hh ⊢
    have hcount : (Nat.card P : ℝ) ≤ Nat.card Q := by
      exact_mod_cast Nat.card_le_card_of_injective code hi
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos n).le).trans
    change (Nat.card Q : ℝ)/subgroupCountBenchmark (2*r+4*a) ≤ _ at hh
    rwa [he] at hh
  · have : IsEmpty {H // smallMixedProfileAt n a H} := ⟨fun H => h
      ⟨H.property.1,H.property.2.1,H.property.2.2.choose,H.property.2.2.choose_spec.choose⟩⟩
    rw [subgroupFamilyRatio,Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
    positivity

/-- Small cyclic-four packets over even critical orbits meet every
inverse-polynomial bound, with the original labelled benchmark. -/
theorem small_mixed_evenCriticalProfile_polynomial (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasSmallRealizedMixedEvenCriticalProfile ≤ 128/((n+1 : ℕ) : ℝ)^k := by
  classical
  filter_upwards [eventually_cyclicFour_small_profile_overhead_le k] with n hn
  let P := {H : Subgroup (Perm (Fin n)) // HasSmallRealizedMixedEvenCriticalProfile H}
  let Q (a : Fin (n+1)) := {H : Subgroup (Perm (Fin n)) // smallMixedProfileAt n a.val H}
  let code (H : P) : Σ a : Fin (n+1), Q a := by
    let a := H.property.choose
    have ha : a < n+1 := by
      obtain ⟨r,hr,_⟩ := H.property.choose_spec.2.2
      omega
    exact ⟨⟨a,ha⟩,H.val,H.property.choose_spec⟩
  have hi : Function.Injective code := fun _ _ h => Subtype.ext
    (congrArg (fun q : Σ a : Fin (n+1), Q a => q.2.val) h)
  have hraw := Nat.card_le_card_of_injective code hi
  rw [Nat.card_sigma] at hraw
  have hcount : (Nat.card P : ℝ) ≤ ∑ a : Fin (n+1), (Nat.card (Q a) : ℝ) := by
    exact_mod_cast hraw
  let z : ℝ := ((n+1 : ℕ) : ℝ)
  have hrow (a : Fin (n+1)) : subgroupFamilyRatio n (smallMixedProfileAt n a.val) ≤
      (128/z^k)/z := by
    by_cases ha : a.val < 64*(Nat.log 2 n+1)
    · apply smallMixedProfileAt_ratio_le.trans
      apply (le_div_iff₀ (by dsimp [z]; positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left (hn a.val ha) (show (0 : ℝ) ≤ 128 by norm_num)
      simp only [Nat.cast_add,Nat.cast_one] at hh ⊢
      convert hh using 1 <;> dsimp only [z] <;> push_cast <;> ring
    · have : IsEmpty (Q a) := ⟨fun H => ha H.property.2.1⟩
      rw [subgroupFamilyRatio]
      change (Nat.card (Q a) : ℝ)/_ ≤ _
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
      dsimp only [z]
      positivity
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun a _ => hrow a)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change z*((128/z^k)/z) = 128/z^k
  field_simp [show z ≠ 0 by dsimp only [z]; positivity]

/-- The small mixed profile family may be deleted from the even forward recurrence. -/
theorem small_mixed_evenCriticalProfile_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasSmallRealizedMixedEvenCriticalProfile H) := by
  intro k
  refine ⟨128,by norm_num,?_⟩
  filter_upwards [small_mixed_evenCriticalProfile_polynomial k] with n hn
  intro _
  exact hn.trans (le_mul_of_one_le_right (by positivity) (one_le_evenForwardSum n))

/-- After deleting the large packets, a mixed cover outside the purely
critical family satisfies the even forward bound. -/
theorem small_cyclicFour_or_evenCritical_cover_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasCyclicFourOrEvenCriticalOrbitCover H ∧
      ¬ HasEvenCriticalOrbitCover H ∧ ¬ HasLargeCyclicFourPacket H) := by
  apply small_mixed_evenCriticalProfile_even_polynomial.mono
  rintro n hn H ⟨h,hcrit,hsmall⟩
  let a := Nat.card (regularCyclicFourSupports H)
  let r := n/2-2*a
  exact ⟨a,h.regularSupportCount_pos hcrit,regularCyclicFourSupports_card_lt_of_not_large H hsmall,
    r,h.hasRealizedProfile hn⟩

/-- info: 'Erdos1162.small_cyclicFour_or_evenCritical_cover_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_cyclicFour_or_evenCritical_cover_even_polynomial

end Erdos1162

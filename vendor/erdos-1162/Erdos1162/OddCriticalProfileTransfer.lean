module

public import Erdos1162.CriticalProfileProduct
public import Erdos1162.EvenCriticalWeightLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer of odd critical profiles to even profiles

Defines `oddProfileToEven`, which drops the singleton or replaces the symmetric triple by one binary
pair, and shows it is injective within a marker sector (`oddProfileToEven_injective_of_marker_eq`).
`oddProfileToEven_weight_eq` computes the weight change exactly and `oddProfileToEven_weight_le`
bounds it by a factor `R+1`. `card_odd_noncanonical_profile_product_le_of_quotient` injects odd
noncanonical products into even ones through any replacement map that preserves full projections,
has kernel inside every full subgroup, and pulls the even `profileProductQuotient` kernel back to
the odd one.
-/

@[expose] public section

namespace Erdos1162

variable {R : ℕ}

/-- Drop the singleton or replace the symmetric triple by one binary pair. -/
def oddProfileToEven (p : ↥(profileFiber R true)) : ↥(profileFiber R false) := by
  let raw : OrbitProfile :=
    (((p.val.1.1.1, p.val.1.1.2 + p.val.2.toNat), p.val.1.2), false)
  have hp := (mem_profileFiber.mp p.property).2
  refine ⟨raw, mem_profileFiber.mpr ⟨by simp [raw], ?_⟩⟩
  simp only [profileRank, lightDegree, raw, Bool.toNat_false, Nat.add_zero] at hp ⊢
  omega

/-- The replacement does not change the profile rank. Within a marker sector
it does not identify distinct profiles. -/
theorem oddProfileToEven_injective_of_marker_eq {p q : ↥(profileFiber R true)}
    (hm : p.val.2 = q.val.2) (h : oddProfileToEven p = oddProfileToEven q) : p = q := by
  apply Subtype.ext
  have he := congrArg Subtype.val h
  have hpair := congrArg (fun x : OrbitProfile => x.1.1.1) he
  have hpairCount := congrArg (fun x : OrbitProfile => x.1.1.2) he
  have hoctets := congrArg (fun x : OrbitProfile => x.1.2) he
  change p.val.1.1.2 + p.val.2.toNat = q.val.1.1.2 + q.val.2.toNat at hpairCount
  rw [hm] at hpairCount
  exact Prod.ext (Prod.ext (Prod.ext hpair (Nat.add_right_cancel hpairCount)) hoctets) hm

private theorem pair_orbitWeight_succ (a : ℕ) :
    orbitWeight 2 a = 2 * ((a : ℝ) + 1) * orbitWeight 2 (a + 1) := by
  unfold orbitWeight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [show (a.factorial : ℝ) ≠ 0 by positivity,
    show (a : ℝ) + 1 ≠ 0 by positivity]
  ring

/-- The singleton leaves the profile weight unchanged. Replacing the marker
costs the ratio of its normalizer weight to the additional pair weight. -/
theorem oddProfileToEven_weight_eq (p : ↥(profileFiber R true)) :
    profileWeight p.val =
      (if p.val.2 then ((p.val.1.1.2 : ℝ) + 1) / 3 else 1) *
        profileWeight (oddProfileToEven p).val := by
  cases hs : p.val.2 with
  | false => simp [oddProfileToEven, profileWeight, hs]
  | true =>
    simp only [oddProfileToEven, profileWeight, hs, Bool.toNat_true, Bool.toNat_false,
      pow_one, pow_zero, mul_one]
    rw [pair_orbitWeight_succ p.val.1.1.2]
    simp only [ite_true]
    ring

/-- Absorbing the replacement into a labelled weight sum costs at most one
linear factor per original profile. -/
theorem oddProfileToEven_weight_le (p : ↥(profileFiber R true)) :
    profileWeight p.val ≤ ((R : ℝ) + 1) * profileWeight (oddProfileToEven p).val := by
  have hp := (mem_profileFiber.mp p.property).2
  simp only [profileRank, lightDegree] at hp
  have ha : (p.val.1.1.2 : ℝ) ≤ R := by
    exact_mod_cast (show p.val.1.1.2 ≤ R by omega)
  rw [oddProfileToEven_weight_eq]
  apply mul_le_mul_of_nonneg_right _ (profileWeight_pos _).le
  split_ifs
  · linarith [Nat.cast_nonneg (α := ℝ) p.val.1.1.2]
  · linarith [Nat.cast_nonneg (α := ℝ) R]

/-- A marker replacement whose kernel is contained in every full subgroup
injects the odd noncanonical products into the corresponding even products. -/
theorem card_odd_noncanonical_profile_product_le_of_quotient (p : ↥(profileFiber R true))
    (f : ProfileActionProduct p →* ProfileActionProduct (oddProfileToEven p))
    (hfull : ∀ J : Subgroup (ProfileActionProduct p), HasFullProfileProductProjections p J →
      HasFullProfileProductProjections (oddProfileToEven p) (J.map f))
    (hker : ∀ J : Subgroup (ProfileActionProduct p), HasFullProfileProductProjections p J → f.ker ≤ J)
    (hquotient : (profileProductQuotient (oddProfileToEven p)).ker.comap f =
      (profileProductQuotient p).ker) :
    Nat.card (NoncanonicalProfileProduct p) ≤ Nat.card (NoncanonicalProfileProduct (oddProfileToEven p)) := by
  let encode (J : NoncanonicalProfileProduct p) : NoncanonicalProfileProduct (oddProfileToEven p) :=
    ⟨J.val.map f, hfull J.val J.property.1, by
      intro h
      apply J.property.2
      exact hquotient.symm.le.trans ((Subgroup.comap_mono (f := f) h).trans_eq
        (Subgroup.comap_map_eq_self (hker J.val J.property.1)))⟩
  apply Nat.card_le_card_of_injective encode
  intro J K he
  apply Subtype.ext
  have hmap : J.val.map f = K.val.map f := congrArg Subtype.val he
  have hcomap := congrArg (fun L : Subgroup (ProfileActionProduct (oddProfileToEven p)) => L.comap f) hmap
  rw [Subgroup.comap_map_eq_self (hker J.val J.property.1),
    Subgroup.comap_map_eq_self (hker K.val K.property.1)] at hcomap
  exact hcomap

end Erdos1162

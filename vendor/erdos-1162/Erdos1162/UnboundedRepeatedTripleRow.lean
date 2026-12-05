module

public import Erdos1162.RepeatedTripleRecognition
public import Erdos1162.RepeatedTripleKernelExponent
public import Erdos1162.UniformMarkerBudget
import Mathlib.Tactic.Ring

/-!
# Even forward bounds for repeated triple packets

`HasCompressedBinarySignTriplePacket b t d` describes subgroups of `S_{b+3t}` placed from a subgroup
of `S_b × S_3^t` whose sign image is a `2`-group with `d` sign classes. For even `t ≥ 2`, `d ≤ t`
and large `n = b + 3t`, their family ratio is at most `2^(-t n / 2400)` times the total ratio in
degree `b + 2d` (`compressed_binary_sign_triple_packet_row`). This gives
`even_binary_sign_triple_packet_polynomial` and `positive_marker_defect_polynomial`, and reduces the
even remainder bound to two families
(`even_noncanonical_polynomial_of_binary_and_outside_frontier`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- A literal packet with its binary sign image and its number of sign classes. -/
def HasCompressedBinarySignTriplePacket (b t d : ℕ)
    (H : Subgroup (Perm (Fin (b+3*t)))) : Prop :=
  ∃ (u : Fin (3*t) ↪ Fin (b+3*t)) (S : Subgroup (SymmetricTripleProduct b t)),
    IsPGroup 2 (S.map (tripleSignMap b t)) ∧
      tripleSignClassCount (S.map (tripleSignMap b t)) = d ∧
      S.map (placeSymmetricTriples u) = H

theorem card_hasCompressedBinarySignTriplePacket_le (b t d : ℕ) :
    Nat.card {H // HasCompressedBinarySignTriplePacket b t d H} ≤
      (b+3*t).descFactorial (3*t) * d^t *
        Nat.card (Subgroup (Perm (Fin (b+2*d)))) * (repeatedTripleKernelCharge t d * 3^t) := by
  classical
  let A := {B : Subgroup (TripleSignProduct b t) // IsPGroup 2 B ∧ tripleSignClassCount B = d}
  let F (B : A) := {S : Subgroup (SymmetricTripleProduct b t) // S.map (tripleSignMap b t) = B.val}
  let X := {H // HasCompressedBinarySignTriplePacket b t d H}
  let Code := (Fin (3*t) ↪ Fin (b+3*t)) × (Σ B : A, F B)
  let realize (z : Code) := z.2.2.val.map (placeSymmetricTriples z.1)
  have cover (H : X) : ∃ z : Code, realize z = H.val := by
    obtain ⟨u,S,hS,hd,hH⟩ := H.property
    exact ⟨(u,⟨⟨S.map (tripleSignMap b t),hS,hd⟩,⟨S,rfl⟩⟩),hH⟩
  have hinj : Function.Injective (fun H : X => (cover H).choose) := by
    intro H J he
    exact Subtype.ext ((cover H).choose_spec.symm.trans ((congrArg realize he).trans (cover J).choose_spec))
  let : Fintype A := Fintype.ofFinite A
  have hsum : Nat.card (Σ B : A, F B) ≤ Nat.card A * (repeatedTripleKernelCharge t d * 3^t) := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : A, repeatedTripleKernelCharge t d * 3^t := by
        apply Finset.sum_le_sum
        intro B _
        simpa only [Nat.card_eq_fintype_card] using
          card_fixed_tripleSignImage_le_charge B.val B.property.1 B.property.2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card]
  apply (Nat.card_le_card_of_injective _ hinj).trans
  change Nat.card Code ≤ _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (3*t) ↪ Fin (b+3*t)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc _ (d ^ t),
    Nat.mul_assoc ((b+3*t).descFactorial (3*t))]
  exact Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_right _
    (card_binary_tripleSignImages_classCount_le b t d)))

/-- Each multiplicity row compares the physical packet with the exterior
and two labels for every actual sign class. -/
theorem compressed_binary_sign_triple_packet_row :
    ∀ᶠ n : ℕ in atTop, ∀ b t d : ℕ, n = b+3*t → 2 ≤ t → Even t → d ≤ t →
      subgroupFamilyRatio (b+3*t) (HasCompressedBinarySignTriplePacket b t d) ≤
        (2:ℝ)^(-(t:ℝ)*n/2400) * subgroupFamilyRatio (b+2*d) (fun _ => True) := by
  filter_upwards [marker_comparison_eventually_le 5] with n hn
  intro b t d hdeg ht hEven hd
  let q : ℝ := (if 5*d ≤ 4*t then (2/5:ℝ) else 2/125) * (t:ℝ)^2 + 5*t
  let B := subgroupCountBenchmark
  let m := b+2*d
  have hbudget := hn b t d q hdeg ht hEven hd le_rfl
  have hpow : (repeatedTripleKernelCharge t d:ℝ) ≤ (2:ℝ)^q :=
    repeatedTripleKernelCharge_le_exponent t d ht hd
  have hdesc : (((b+3*t).descFactorial (3*t)):ℝ) ≤ (n:ℝ)^(3*t) := by
    rw [hdeg]
    exact_mod_cast Nat.descFactorial_le_pow (b+3*t) (3*t)
  have hd' : (d:ℝ)^t ≤ (t:ℝ)^t := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd) _
  have hcount := card_hasCompressedBinarySignTriplePacket_le b t d
  have htotal : subgroupFamilyRatio m (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin m))):ℝ) / B m := by
    simp only [subgroupFamilyRatio,Nat.card_subtype_true,B]
  calc
    _ ≤ (((b+3*t).descFactorial (3*t)):ℝ) * (d:ℝ)^t *
          (Nat.card (Subgroup (Perm (Fin m))):ℝ) *
          ((repeatedTripleKernelCharge t d:ℝ) * (3:ℝ)^t) / B n := by
      rw [subgroupFamilyRatio, hdeg]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact_mod_cast hcount
    _ = ((((b+3*t).descFactorial (3*t)):ℝ) * (d:ℝ)^t * (3:ℝ)^t *
          (repeatedTripleKernelCharge t d:ℝ) * (B m / B n)) *
            subgroupFamilyRatio m (fun _ => True) := by
      rw [htotal]
      have hBm : B m ≠ 0 := (subgroupCountBenchmark_pos m).ne'
      have hBn : B n ≠ 0 := (subgroupCountBenchmark_pos n).ne'
      field_simp [hBm,hBn]
    _ ≤ ((n:ℝ)^(3*t) * (t:ℝ)^t * (3:ℝ)^t * (2:ℝ)^q * (B m / B n)) *
          subgroupFamilyRatio m (fun _ => True) := by
      have hB : 0 ≤ B m / B n :=
        div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le
      have htotal0 := familyRatio_nonneg m (fun _ => True)
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (familyRatio_nonneg ..)

/-- A compressed packet in its original degree, with an even number
of at least two designated triples. -/
def CompressedBinarySignTriplePacketAt (n t d : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  2 ≤ t ∧ Even t ∧ d ≤ t ∧
    ∃ (b : ℕ) (e : b+3*t=n), (e ▸ HasCompressedBinarySignTriplePacket b t d) H

def HasEvenBinarySignTriplePacket {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ t d, CompressedBinarySignTriplePacketAt n t d H

private theorem hasEvenBinarySignTriplePacket_of_binarySignTriplePacket {n t : ℕ}
    {H : Subgroup (Perm (Fin n))} (ht : 2 ≤ t) (htEven : Even t)
    (h : HasBinarySignTriplePacketInDegree t H) : HasEvenBinarySignTriplePacket H := by
  obtain ⟨b,e,hpacket⟩ := h
  subst n
  obtain ⟨u,S,hS,hEq⟩ := hpacket
  let d := tripleSignClassCount (S.map (tripleSignMap b t))
  exact ⟨t,d,ht,htEven,tripleSignClassCount_le _,b,rfl,u,S,hS,rfl,hEq⟩

private theorem card_compressedTriplePacketAt_le (b t d n : ℕ) (e : b+3*t=n) :
    Nat.card {H // CompressedBinarySignTriplePacketAt n t d H} ≤
      Nat.card {H // HasCompressedBinarySignTriplePacket b t d H} := by
  subst n
  let f (H : {H // CompressedBinarySignTriplePacketAt (b+3*t) t d H}) :
      {H // HasCompressedBinarySignTriplePacket b t d H} := ⟨H.val, by
    obtain ⟨_,_,_,b',h,h'⟩ := H.property
    obtain rfl : b'=b := by omega
    exact h'⟩
  refine Nat.card_le_card_of_injective f ?_
  intro H J he
  apply Subtype.ext
  exact congrArg (fun z : {H // HasCompressedBinarySignTriplePacket b t d H} => z.val) he

private theorem compressedTriplePacketAt_ratio_le (b t d n : ℕ) (e : b+3*t=n) :
    subgroupFamilyRatio n (CompressedBinarySignTriplePacketAt n t d) ≤
      subgroupFamilyRatio (b+3*t) (HasCompressedBinarySignTriplePacket b t d) := by
  subst n
  unfold subgroupFamilyRatio
  apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
  exact_mod_cast card_compressedTriplePacketAt_le b t d (b+3*t) rfl

private theorem triple_packet_ratio_le_of_multiplicity_bound (n : ℕ) (B : ℝ)
    (hh : ∀ t d : Fin n,
      subgroupFamilyRatio n (CompressedBinarySignTriplePacketAt n t.val d.val) ≤ B) :
    subgroupFamilyRatio n HasEvenBinarySignTriplePacket ≤ (n:ℝ)*(n:ℝ)*B := by
  classical
  let X := {H : Subgroup (Perm (Fin n)) // HasEvenBinarySignTriplePacket H}
  let A (p : Fin n × Fin n) :=
    {H : Subgroup (Perm (Fin n)) // CompressedBinarySignTriplePacketAt n p.1.val p.2.val H}
  have mark (H : X) : ∃ p : Fin n × Fin n,
      CompressedBinarySignTriplePacketAt n p.1.val p.2.val H.val := by
    obtain ⟨t,d,ht,hEven,hd,b,e,hH⟩ := H.property
    exact ⟨(⟨t,by omega⟩,⟨d,by omega⟩),ht,hEven,hd,b,e,hH⟩
  let enc (H : X) : Σ p, A p := ⟨(mark H).choose,H.val,(mark H).choose_spec⟩
  have hi : Function.Injective enc :=
    fun _ _ h => Subtype.ext (congrArg (fun z : Σ p, A p => z.2.val) h)
  have hc : (Nat.card X:ℝ) ≤ ∑ p : Fin n × Fin n, (Nat.card (A p):ℝ) := by
    have h := Nat.card_le_card_of_injective enc hi
    rw [Nat.card_sigma] at h
    exact_mod_cast h
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun p _ => hh p.1 p.2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]

set_option maxHeartbeats 900000 in
/-- Summing the multiplicities costs only two powers of the ambient degree. -/
theorem even_binary_sign_triple_packet_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasEvenBinarySignTriplePacket H) := by
  intro k
  let D : ℝ := (2:ℝ)^(k+2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [compressed_binary_sign_triple_packet_row,
    eventually_shifted_pow_le_mul_two_rpow 1 (k+2) (show (0:ℝ)<1/600 by norm_num)]
    with n hn hdec
  intro _
  let E : ℝ := (2:ℝ)^(-(n:ℝ)/1200)
  have hEpos : 0 < E := Real.rpow_pos_of_pos (by norm_num) _
  let s : ℝ := ((n+1:ℕ):ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have he : E ≤ D / s^(k+2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    have h := mul_le_mul_of_nonneg_right hdec hEpos.le
    change s^(k+2)*E ≤ ((1+1:ℕ):ℝ)^(k+2)*(2:ℝ)^((1/600:ℝ)*n/2)*E at h
    have hexp : (2:ℝ)^((1/600:ℝ)*n/2)*E = 1 := by
      dsimp only [E]
      rw [← Real.rpow_add (by norm_num),
        show (1/600:ℝ)*n/2+(-(n:ℝ)/1200) = 0 by ring, Real.rpow_zero]
    rw [mul_assoc,hexp,mul_one] at h
    simpa only [D,Nat.reduceAdd,Nat.cast_ofNat] using h
  have hsum : 0 ≤ evenForwardSum n := by
    unfold evenForwardSum
    exact add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => familyRatio_nonneg ..))
  have each (t d : Fin n) : subgroupFamilyRatio n (CompressedBinarySignTriplePacketAt n t.val d.val) ≤
      E * evenForwardSum n := by
    by_cases h : Nonempty {H // CompressedBinarySignTriplePacketAt n t.val d.val H}
    · obtain ⟨ht,hEven,hd,b,e,_⟩ := h.some.property
      have hsub := compressedTriplePacketAt_ratio_le b t.val d.val n e
      have hm : subgroupFamilyRatio (b+2*d.val) (fun _ => True) ≤ evenForwardSum n := by
        apply le_trans _ (le_add_of_nonneg_left zero_le_one)
        exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
          (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega : b+2*d.val<n+1))
      apply (hsub.trans (hn b t.val d.val e.symm ht hEven hd)).trans
      have hE : (2:ℝ)^(-(t.val:ℝ)*n/2400) ≤ E := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have ht' : (2:ℝ) ≤ t.val := by exact_mod_cast ht
        change -(t.val:ℝ)*n/2400 ≤ -(n:ℝ)/1200
        nlinarith only [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_mul hE hm (familyRatio_nonneg ..) hEpos.le
    · have : IsEmpty {H // CompressedBinarySignTriplePacketAt n t.val d.val H} :=
        ⟨fun H => h ⟨H⟩⟩
      simpa only [subgroupFamilyRatio, Nat.card_of_isEmpty, Nat.cast_zero, zero_div] using
        mul_nonneg hEpos.le hsum
  apply (triple_packet_ratio_le_of_multiplicity_bound n _ each).trans
  calc
    _ ≤ (n:ℝ)*(n:ℝ)*((D/s^(k+2))*evenForwardSum n) := by gcongr
    _ ≤ s*s*((D/s^(k+2))*evenForwardSum n) := by
      have hns : (n:ℝ) ≤ s := by dsimp [s]; simp
      gcongr
    _ = _ := by
      change s*s*((D/s^(k+2))*evenForwardSum n) =
        (D/s^k)*evenForwardSum n
      rw [pow_add]
      field_simp

/-- Every positive marker defect has the normalized polynomial forward bound
in even degree, uniformly in the number of actual triples. -/
theorem positive_marker_defect_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNativePositiveMarkerDefect H) := by
  have hfixed : EvenFamilyPolynomialForwardBound (fun _ H => HasCommonFixedPoint H) :=
    even_common_fixed_point_polynomial
  apply (hfixed.union even_binary_sign_triple_packet_polynomial).mono
  intro n hn H hH
  by_cases hf : HasCommonFixedPoint H
  · exact Or.inl hf
  have hzero : actualOrbitCount H 1 = 0 := by
    classical
    unfold actualOrbitCount
    let : IsEmpty {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1} := ⟨fun o => by
      have hcard : Nat.card (MulAction.orbit H o.val.out) = 1 := by
        rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
        exact o.property
      rw [Nat.card_eq_fintype_card] at hcard
      have hpoint := mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard
      exact hf ⟨o.val.out,fun g hg => mem_fixedPoints.mp hpoint ⟨g,hg⟩⟩⟩
    exact Nat.card_of_isEmpty
  let t := actualOrbitCount H 3
  have hdefect := hH.2
  have ht : 2 ≤ t := by dsimp [t]; omega
  have htEven : Even t := by
    have he := hH.1.orbitCount_modEq
    rw [hzero, add_zero] at he
    change n % 2 = t % 2 at he
    exact Nat.even_iff.mpr (he.symm.trans (Nat.even_iff.mp hn))
  exact Or.inr (hasEvenBinarySignTriplePacket_of_binarySignTriplePacket ht htEven
    (hH.1.hasBinarySignTriplePacketInDegree (show actualOrbitCount H 3=t from rfl)))

/-- The even noncanonical estimate now needs only the binary error and the
family outside the native orbit frontier at degree five. -/
theorem even_noncanonical_polynomial_of_binary_and_outside_frontier
    (hbinary : EvenFamilyPolynomialForwardBound (fun _ H => IsNativeNoncriticalBinary H))
    (houtside : EvenFamilyPolynomialForwardBound (OutsideNativeEvenFrontier 5)) :
    EvenRemainderHasPolynomialForwardBounds :=
  even_noncanonical_polynomial_of_outside_frontier hbinary positive_marker_defect_polynomial houtside

end Erdos1162

/-- info: 'Erdos1162.positive_marker_defect_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.positive_marker_defect_polynomial

/-- info: 'Erdos1162.even_noncanonical_polynomial_of_binary_and_outside_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_noncanonical_polynomial_of_binary_and_outside_frontier

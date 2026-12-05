module

public import Erdos1162.UnboundedRepeatedTripleRow
public import Erdos1162.OddZeroDefectPredecessorBudget
public import Erdos1162.OddUniformMarkerBudget
import Mathlib.Tactic.Ring

/-!
# Odd packets of binary sign triples

`odd_compressed_binary_sign_triple_packet_row` shows that, for all large `n = b+3t`, the ratio of
subgroups with a compressed packet of an odd number `t ≥ 3` of triples and `d` sign classes
(`1 ≤ d ≤ t`) is at most `24576·2^(-tn/7200)` times the total ratio in degree `b+2d`, comparing with
the exterior and one sign pair per character class. Defines `HasOddBinarySignTriplePacket` with its
odd polynomial forward bounds (`odd_binary_sign_triple_packet_polynomial`), and
`odd_positive_marker_without_fixed_points_polynomial` gives every odd polynomial forward bound for
fixed-point-free subgroups with positive native marker defect.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- The original odd packet compares with the exterior and one sign pair
per actual character class. -/
theorem odd_compressed_binary_sign_triple_packet_row :
    ∀ᶠ n : ℕ in atTop, ∀ b t d : ℕ, n = b+3*t → 3 ≤ t → Odd t → 1 ≤ d → d ≤ t →
      subgroupFamilyRatio (b+3*t) (HasCompressedBinarySignTriplePacket b t d) ≤
        (24576:ℝ)*(2:ℝ)^(-(t:ℝ)*n/7200) *
          subgroupFamilyRatio (b+2*d) (fun _ => True) := by
  filter_upwards [odd_uniform_marker_comparison_budget] with n hn
  intro b t d hdeg ht hodd hpos hd
  let q : ℝ := (if 5*d ≤ 4*t then (2/5:ℝ) else 2/125) * (t:ℝ)^2 + 5*t
  let B := subgroupCountBenchmark
  let m := b+2*d
  have hbudget := hn b t d hdeg ht hodd hpos hd
  have hpow : (repeatedTripleKernelCharge t d:ℝ) ≤ (2:ℝ)^q :=
    repeatedTripleKernelCharge_le_exponent t d (by omega) hd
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

/-- At least three odd-numbered triples with their actual sign classes. -/
def OddCompressedBinarySignTriplePacketAt (n t d : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  3 ≤ t ∧ Odd t ∧ 1 ≤ d ∧ d ≤ t ∧
    ∃ (b : ℕ) (e : b+3*t=n), (e ▸ HasCompressedBinarySignTriplePacket b t d) H

def HasOddBinarySignTriplePacket {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ t d, OddCompressedBinarySignTriplePacketAt n t d H

private theorem hasOddBinarySignTriplePacket_of_binarySignTriplePacket {n t : ℕ}
    {H : Subgroup (Perm (Fin n))} (ht : 3 ≤ t) (htodd : Odd t)
    (h : HasBinarySignTriplePacketInDegree t H) : HasOddBinarySignTriplePacket H := by
  obtain ⟨b,e,hpacket⟩ := h
  subst n
  obtain ⟨u,S,hS,hEq⟩ := hpacket
  let d := tripleSignClassCount (S.map (tripleSignMap b t))
  exact ⟨t,d,ht,htodd,tripleSignClassCount_pos _ (by omega),tripleSignClassCount_le _,
    b,rfl,u,S,hS,rfl,hEq⟩

private theorem odd_compressedTriplePacketAt_ratio_le (b t d n : ℕ) (e : b+3*t=n) :
    subgroupFamilyRatio n (OddCompressedBinarySignTriplePacketAt n t d) ≤
      subgroupFamilyRatio (b+3*t) (HasCompressedBinarySignTriplePacket b t d) := by
  subst n
  apply familyRatio_mono
  rintro H ⟨_,_,_,_,b',hb',h⟩
  obtain rfl : b'=b := by omega
  exact h

private theorem odd_triple_packet_ratio_le_of_multiplicity_bound (n : ℕ) (B : ℝ)
    (hh : ∀ t d : Fin n,
      subgroupFamilyRatio n (OddCompressedBinarySignTriplePacketAt n t.val d.val) ≤ B) :
    subgroupFamilyRatio n HasOddBinarySignTriplePacket ≤ (n:ℝ)*(n:ℝ)*B := by
  classical
  let X := {H : Subgroup (Perm (Fin n)) // HasOddBinarySignTriplePacket H}
  let A (p : Fin n × Fin n) :=
    {H : Subgroup (Perm (Fin n)) // OddCompressedBinarySignTriplePacketAt n p.1.val p.2.val H}
  have mark (H : X) : ∃ p : Fin n × Fin n,
      OddCompressedBinarySignTriplePacketAt n p.1.val p.2.val H.val := by
    obtain ⟨t,d,ht,hodd,hpos,hd,b,e,hH⟩ := H.property
    exact ⟨(⟨t,by omega⟩,⟨d,by omega⟩),ht,hodd,hpos,hd,b,e,hH⟩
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
/-- The two multiplicity marks are absorbed by the odd exponential estimate. -/
theorem odd_binary_sign_triple_packet_polynomial :
    OddFamilyPolynomialForwardBound (fun _ H => HasOddBinarySignTriplePacket H) := by
  intro k
  let D : ℝ := (24576:ℝ)*(2:ℝ)^(k+2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [odd_compressed_binary_sign_triple_packet_row,
    eventually_shifted_pow_le_mul_two_rpow 1 (k+2) (show (0:ℝ)<1/1200 by norm_num)]
    with n hn hdec
  intro _
  let E : ℝ := (24576:ℝ)*(2:ℝ)^(-(n:ℝ)/2400)
  have hEpos : 0 < E := by dsimp [E]; positivity
  let s : ℝ := ((n+1:ℕ):ℝ)
  let S : ℝ := 1 + ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hs : 0 < s := by dsimp [s]; positivity
  have he : E ≤ D / s^(k+2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hbase : s^(k+2) * (2:ℝ)^(-(n:ℝ)/2400) ≤ (2:ℝ)^(k+2) := by
      have hpow : 0 ≤ (2:ℝ)^(-(n:ℝ)/2400) := by positivity
      have h := mul_le_mul_of_nonneg_right hdec hpow
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
        show (1/1200:ℝ)*n/2+(-(n:ℝ)/2400) = 0 by ring, Real.rpow_zero, mul_one] at h
      simpa only [Nat.reduceAdd,Nat.cast_ofNat] using h
    calc
      _ = (24576:ℝ)*(s^(k+2) * (2:ℝ)^(-(n:ℝ)/2400)) := by dsimp [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by norm_num)
  have hS : 0 ≤ S := add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => familyRatio_nonneg ..))
  have each (t d : Fin n) : subgroupFamilyRatio n (OddCompressedBinarySignTriplePacketAt n t.val d.val) ≤
      E*S := by
    by_cases h : Nonempty {H // OddCompressedBinarySignTriplePacketAt n t.val d.val H}
    · obtain ⟨ht,hodd,hpos,hd,b,e,_⟩ := h.some.property
      have hsub := odd_compressedTriplePacketAt_ratio_le b t.val d.val n e
      have hm : subgroupFamilyRatio (b+2*d.val) (fun _ => True) ≤ S := by
        apply le_trans _ (le_add_of_nonneg_left zero_le_one)
        exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
          (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega : b+2*d.val<n))
      apply (hsub.trans (hn b t.val d.val e.symm ht hodd hpos hd)).trans
      have hE : (24576:ℝ)*(2:ℝ)^(-(t.val:ℝ)*n/7200) ≤ E := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have ht' : (3:ℝ) ≤ t.val := by exact_mod_cast ht
        change -(t.val:ℝ)*n/7200 ≤ -(n:ℝ)/2400
        nlinarith only [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_mul hE hm (familyRatio_nonneg ..) hEpos.le
    · have : IsEmpty {H // OddCompressedBinarySignTriplePacketAt n t.val d.val H} :=
        ⟨fun H => h ⟨H⟩⟩
      simpa only [subgroupFamilyRatio,Nat.card_of_isEmpty,Nat.cast_zero,zero_div] using
        mul_nonneg hEpos.le hS
  apply (odd_triple_packet_ratio_le_of_multiplicity_bound n _ each).trans
  calc
    _ ≤ (n:ℝ)*(n:ℝ)*((D/s^(k+2))*S) := by gcongr
    _ ≤ s*s*((D/s^(k+2))*S) := by
      have hns : (n:ℝ) ≤ s := by dsimp [s]; simp
      gcongr
    _ = (D/s^k)*S := by
      rw [pow_add]
      field_simp

/-- Count the positive marker defect without fixed points in odd degree
by taking all actual triples as the original marked packet. -/
theorem odd_positive_marker_without_fixed_points_polynomial :
    OddFamilyPolynomialForwardBound
      (fun _ H => HasNativePositiveMarkerDefect H ∧ ¬ HasCommonFixedPoint H) := by
  intro k
  obtain ⟨C,hC,hrow⟩ := odd_binary_sign_triple_packet_polynomial k
  refine ⟨C,hC,?_⟩
  filter_upwards [hrow] with n hrow
  intro hodd
  apply le_trans (familyRatio_mono n (Q := HasOddBinarySignTriplePacket) ?_) (hrow hodd)
  intro H hH
  have hzero : actualOrbitCount H 1 = 0 := by
    classical
    unfold actualOrbitCount
    let : IsEmpty {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1} := ⟨fun o => by
      have hcard : Nat.card (MulAction.orbit H o.val.out) = 1 := by
        rw [← orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq']
        exact o.property
      rw [Nat.card_eq_fintype_card] at hcard
      have hpoint := mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard
      exact hH.2 ⟨o.val.out,fun g hg => mem_fixedPoints.mp hpoint ⟨g,hg⟩⟩⟩
    exact Nat.card_of_isEmpty
  let t := actualOrbitCount H 3
  have hn : n%2 = 1 := by obtain ⟨_,h⟩ := hodd; omega
  have hnum := hH.1.2
  have ht : 3 ≤ t := by rw [hzero,hn] at hnum; dsimp [t]; omega
  have hparity := hH.1.1.orbitCount_modEq
  change n%2 = (actualOrbitCount H 3 + actualOrbitCount H 1)%2 at hparity
  have htodd : Odd t := by
    rw [Nat.odd_iff]
    simpa only [hzero,add_zero,hn,t] using hparity.symm
  exact hasOddBinarySignTriplePacket_of_binarySignTriplePacket ht htodd
    (hH.1.1.hasBinarySignTriplePacketInDegree (show actualOrbitCount H 3 = t from rfl))

end Erdos1162

/-- info: 'Erdos1162.odd_positive_marker_without_fixed_points_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_positive_marker_without_fixed_points_polynomial

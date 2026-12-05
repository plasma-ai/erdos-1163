module

public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.RepeatedTriplePacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward rows for packets of repeated triples

`HasBinarySignTriplePacketInDegree t H` describes a placement of `t` designated triples for which
the joint image on the exterior and the triple signs is a `2`-group. For `t ≥ 2`,
`binary_sign_triple_packet_normalized_row` bounds the family ratio at degree `b+3t` by
`repeatedTriplePointingConstant t · (b+3t+1)^(4t+2) · 2^(-(b+3t)/8)` times the total ratio at
`b+2t`. For each fixed `t ≥ 2`, `binary_sign_triple_packet_polynomial` gives the even polynomial
forward bound.
-/

@[expose] public section

open Equiv Filter

namespace Erdos1162

/-- Exactly this many designated triples, with the binary sign image on the
original exterior and on all triple coordinates. -/
def HasBinarySignTriplePacketInDegree (t : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (b : ℕ) (e : b+3*t=n), (e ▸ HasBinarySignTriplePacket b t) H

private theorem hasBinarySignTriplePacketInDegree_iff (b t : ℕ)
    (H : Subgroup (Perm (Fin (b+3*t)))) :
    HasBinarySignTriplePacketInDegree t H ↔ HasBinarySignTriplePacket b t H := by
  constructor
  · rintro ⟨b', e, h⟩
    obtain rfl : b'=b := by omega
    exact h
  · intro h
    exact ⟨b,rfl,h⟩

noncomputable def repeatedTriplePointingConstant (t : ℕ) : ℝ :=
  (repeatedTripleLiftBound t:ℝ) * (4*(2:ℝ)^((((t/2:ℕ):ℝ)+1)/4))*2^(t+2)

/-- The row for a fixed number of marked triples uses the labelled sign
comparator of degree b+2t. -/
theorem binary_sign_triple_packet_normalized_row (b t : ℕ) (ht : 2 ≤ t) :
    subgroupFamilyRatio (b+3*t) (HasBinarySignTriplePacket b t) ≤
      repeatedTriplePointingConstant t * ((b+3*t+1:ℕ):ℝ)^(4*t+2) * (2:ℝ)^(-(1/8:ℝ)*(b+3*t)) *
        subgroupFamilyRatio (b+2*t) (fun _ => True) := by
  let n := b+3*t
  let d := b+2*t
  have hnd : d+t=n := by dsimp [n,d]; omega
  let E : ℝ := (2:ℝ)^(-(1/8:ℝ)*n)
  have hfac : (n.descFactorial (3*t):ℝ) ≤ ((n+1:ℕ):ℝ)^(3*t) := by
    exact_mod_cast (Nat.descFactorial_le_pow n (3*t)).trans (Nat.pow_le_pow_left (by omega) _)
  have hmark : (1:ℝ) ≤ n.descFactorial t := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by dsimp [n]; omega : t ≤ n)
  have hrate : (2:ℝ)^(-(((t/2:ℕ):ℝ)/4)*d) ≤ E := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have ht' : (1:ℝ) ≤ (t/2:ℕ) := by exact_mod_cast (show 1 ≤ t/2 by omega)
    have hd : (n:ℝ) ≤ 2*d := by exact_mod_cast (show n ≤ 2*d by dsimp [n,d]; omega)
    have hmul := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) d)
    linarith only [hd,hmul]
  have hbench : subgroupCountBenchmark d/subgroupCountBenchmark n ≤
      (4*(2:ℝ)^((((t/2:ℕ):ℝ)+1)/4))*(2*((n:ℝ)+1))^(t+2)*E := by
    calc
      _ ≤ (n.descFactorial t:ℝ)*subgroupCountBenchmark d/subgroupCountBenchmark n :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left (subgroupCountBenchmark_pos d).le hmark)
          (subgroupCountBenchmark_pos n).le
      _ ≤ _ := by
        have h := benchmark_pointing_le d t
        rw [hnd] at h
        exact h.trans (mul_le_mul_of_nonneg_left hrate (by positivity))
  have hcount := card_hasBinarySignTriplePacket_le b t
  have htotal : subgroupFamilyRatio d (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin d))):ℝ)/subgroupCountBenchmark d := by
    simp only [subgroupFamilyRatio,Nat.card_subtype_true]
  let L : ℝ := repeatedTripleLiftBound t
  have hL : 0 ≤ L := by dsimp [L]; positivity
  calc
    _ ≤ ((n.descFactorial (3*t):ℝ)*(Nat.card (Subgroup (Perm (Fin d)))*L))/subgroupCountBenchmark n := by
      rw [subgroupFamilyRatio]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos n).le
      dsimp only [n,d,L]
      exact_mod_cast hcount
    _ = (n.descFactorial (3*t):ℝ)*L*(subgroupCountBenchmark d/subgroupCountBenchmark n)*
          subgroupFamilyRatio d (fun _ => True) := by
      rw [htotal]
      field_simp [(subgroupCountBenchmark_pos d).ne',(subgroupCountBenchmark_pos n).ne']
    _ ≤ ((n+1:ℕ):ℝ)^(3*t)*L*
          ((4*(2:ℝ)^((((t/2:ℕ):ℝ)+1)/4))*(2*((n:ℝ)+1))^(t+2)*E)*
            subgroupFamilyRatio d (fun _ => True) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hfac hL) hbench
          (div_nonneg (subgroupCountBenchmark_pos d).le (subgroupCountBenchmark_pos n).le)
          (mul_nonneg (by positivity) hL))
        (familyRatio_nonneg ..)
    _ = _ := by
      have hexp : 4*t+2 = 3*t+(t+2) := by omega
      simp only [n,E,L,repeatedTriplePointingConstant,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,mul_pow,hexp,pow_add]
      ring

set_option maxHeartbeats 800000 in
/-- For each fixed positive even-marker packet size the normalized forward
row pays every fixed polynomial placement cost. -/
theorem binary_sign_triple_packet_polynomial (t : ℕ) (ht : 2 ≤ t) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasBinarySignTriplePacketInDegree t H) := by
  intro k
  let p := 4*t+2
  let D := repeatedTriplePointingConstant t
  have hD : 0 ≤ D := by dsimp [D,repeatedTriplePointingConstant]; positivity
  refine ⟨D*(2:ℝ)^(p+k),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3*t),
    eventually_shifted_pow_le_mul_two_rpow 1 (p+k) (show (0:ℝ)<1/8 by norm_num)]
    with n hn hpoly
  replace hpoly : ((n+1:ℕ):ℝ)^(p+k)*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(p+k)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8)*n = -((1/8)/2)*n by ring] at h
  intro _
  let b := n-3*t
  let B : ℝ := ((n+1:ℕ):ℝ)
  let E : ℝ := (2:ℝ)^(-(1/8:ℝ)*n)
  have hb : b+3*t=n := Nat.sub_add_cancel hn
  have hrow (a : ℕ) : subgroupFamilyRatio (a+3*t) (HasBinarySignTriplePacketInDegree t) ≤
      D*((a+3*t+1:ℕ):ℝ)^p*(2:ℝ)^(-(1/8:ℝ)*(a+3*t))*
        subgroupFamilyRatio (a+2*t) (fun _ => True) := by
    apply (familyRatio_mono (a+3*t) (fun H => (hasBinarySignTriplePacketInDegree_iff a t H).mp)).trans
      (binary_sign_triple_packet_normalized_row a t ht)
  have hrow := hrow b
  rw [hb] at hrow
  have hbR : (b:ℝ)+3*(t:ℝ)=n := by exact_mod_cast hb
  rw [hbR] at hrow
  have hhalf : (2:ℝ)^(-((1/8:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : B^(p+k)*E ≤ (2:ℝ)^(p+k) := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity) hhalf)
    simpa only [B,E,Nat.reduceAdd,Nat.cast_ofNat] using hpoly
  have hcoeff : D*B^p*E ≤ (D*2^(p+k))/B^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = D*(B^(p+k)*E) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hD
  have hsum : subgroupFamilyRatio (b+2*t) (fun _ => True) ≤ evenForwardSum n := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega : b+2*t<n+1))
  exact hrow.trans (mul_le_mul hcoeff hsum (familyRatio_nonneg ..) (by positivity))

end Erdos1162

/-- info: 'Erdos1162.binary_sign_triple_packet_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.binary_sign_triple_packet_polynomial

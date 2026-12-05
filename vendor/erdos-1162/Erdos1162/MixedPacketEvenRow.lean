module

public import Erdos1162.BenchmarkPointingSquare
public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.MixedPacketFrontier
public import Erdos1162.RemainderCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion recurrence for mixed packets of triples and quadruples

For exterior families `P` satisfying `BinaryTripleExterior`, `mixed_packet_deletion_over` bounds the
family ratio for a packet of `c` cyclic triples and `t` alternating quadruples by `4·2^(-wn/320)`
times the exterior ratio, for all large `n = b+w` and `w = 3c+4t > 0`. Summing over multiplicities,
`mixed_packet_recurrence_over` eventually bounds the ratio by `4·2^(-n/320)/n` times the sum of the
exterior family ratios in smaller degrees. For native mixed packets, `mixed_packet_recurrence` uses
the total subgroup ratios in that sum.
-/

@[expose] public section

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

private theorem eventually_mixed_packet_log_square (D : ℕ) :
    ∀ᶠ w : ℕ in atTop, D * (Nat.log 2 w + 1)^2 ≤ w := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).eventually_lt_const (show (0:ℝ) < 1/(4*(D+1)) by positivity))
  filter_upwards [eventually_ge_atTop (2^(j+1) : ℕ)] with w hw
  have hwpos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos _) hw
  let l := Nat.log 2 w
  have hl : j+1 ≤ l := (Nat.le_log_iff_pow_le (by decide) hwpos.ne').mpr hw
  have h := hj l (by omega)
  change (l:ℝ)^2 / 2^l < 1 / (4*((D:ℝ)+1)) at h
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^l) (by positivity)).mp h
  have hnat : 4*(D+1)*l^2 ≤ 2^l := by exact_mod_cast (by linarith : (4*((D:ℝ)+1))*(l:ℝ)^2 ≤ 2^l)
  apply le_trans _ (Nat.pow_log_le_self 2 hwpos.ne')
  change D * (l+1)^2 ≤ 2^l
  apply le_trans _ hnat
  have hsq : (l+1)^2 ≤ 4*l^2 := by nlinarith only [hl, Nat.mul_le_mul hl hl, Nat.zero_le j, Nat.zero_le (j*j)]
  nlinarith only [Nat.mul_le_mul_left D hsq, Nat.zero_le (l*l)]

private theorem mixedPacketBound_le_exponent (c t : ℕ) :
    (mixedPacketBound c t : ℝ) ≤ (2:ℝ)^((2/5:ℝ)*(c+t+1)^2+(t:ℝ)^2/2+2*(3*c+4*t)) := by
  let s := c+t
  let w := 3*c+4*t
  let a := (s+1)^2/4
  let d := t^2/4
  have h3 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<3^5)
    (by norm_num : (3:ℝ)^5 ≤ 2^8)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h3
  norm_num at h3
  have ha : 4*a ≤ (s+1)^2 := by dsimp [a]; omega
  have hd : 4*d ≤ t^2 := by dsimp [d]; omega
  have hfac : (3^c * 12^t)*(s+1)*2^t ≤ 2^(2*w) := by
    have h1 : 3^c ≤ 2^(2*c) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have h2 : 12^t ≤ 2^(4*t) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have h := Nat.mul_le_mul_right (2^t) (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (s.lt_two_pow_self))
    apply h.trans
    rw [← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [s,w]
    omega
  have hpow : mixedPacketBound c t ≤ 2^(2*w+2*d)*3^a := by
    unfold mixedPacketBound
    change (3^c * 12^t)*((s+1)*3^a)*(2^t*4^d) ≤ _
    calc
      _ = ((3^c * 12^t)*(s+1)*2^t) * (4^d*3^a) := by ring
      _ ≤ 2^(2*w) * (4^d*3^a) := Nat.mul_le_mul_right _ hfac
      _ = _ := by rw [pow_add,pow_mul 2 2 d]; ring
  have he : (mixedPacketBound c t:ℝ) ≤ (2:ℝ)^(2*w+2*d)*(3:ℝ)^a := by exact_mod_cast hpow
  have rt : (3:ℝ)^a = (2:ℝ)^(Real.logb 2 3*(a:ℝ)) := by
    rw [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),Real.rpow_natCast]
  rw [rt,← Real.rpow_natCast (2:ℝ) (2*w+2*d),← Real.rpow_add (by norm_num : (0:ℝ)<2)] at he
  apply he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have ha' : 4*(a:ℝ) ≤ ((c:ℝ)+t+1)^2 := by exact_mod_cast ha
  have hd' : 4*(d:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast hd
  dsimp only [w]
  push_cast
  nlinarith only [ha',hd',mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) a)]

/-- A nonempty packet of cyclic triples and alternating quadruples pays an
exponential factor relative to the count of its admissible exteriors. -/
theorem mixed_packet_deletion_over (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (hexterior : ∀ b J, P b J → BinaryTripleExterior J) :
    ∀ᶠ n : ℕ in atTop, ∀ b c t : ℕ, b+(3*c+4*t) = n → 0 < 3*c+4*t →
      subgroupFamilyRatio (b+(3*c+4*t)) (HasMixedPacketOver b c t (P b)) ≤
        4 * (2:ℝ)^(-((3*c+4*t:ℕ):ℝ)*n/320) * subgroupFamilyRatio b (P b) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_mixed_packet_log_square 8192)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro b c t hdeg hwidth
  let w := 3*c+4*t
  let k := w/2
  let l := Nat.log 2 (n+1)+1
  have hl : 1 ≤ l := Nat.succ_pos _
  have hlog : 8192*l^2 ≤ n+1 := hN (n+1) (by omega)
  have hloglin : 640*(l+3) ≤ n := by
    have hs := Nat.mul_le_mul_right l hl
    nlinarith only [hlog, hs, hl]
  have hw : 3 ≤ w := by dsimp [w] at *; by_cases hc : c = 0 <;> omega
  have hk1 : w ≤ 2*k+1 := by dsimp [k]; omega
  have hk2 : w ≤ 3*k := by dsimp [k]; omega
  have hkw : k+1 ≤ w := by dsimp [k]; omega
  have hpoint := benchmark_pointing_le_with_half_square b w k (by dsimp [k]; omega)
  have hbase : 2*(n+1) ≤ 2^(l+1) := by
    rw [pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2
      (Nat.lt_pow_succ_log_self (by decide : (1:ℕ)<2) (n+1)).le
  have hpoly : (2*(((b+w:ℕ):ℝ)+1))^(w+2) ≤ (2:ℝ)^(((l:ℝ)+1)*(w+2)) := by
    have he := Nat.pow_le_pow_left hbase (w+2)
    rw [← pow_mul] at he
    have he' : ((2*(n+1):ℕ):ℝ)^(w+2) ≤ (2:ℝ)^((l+1)*(w+2)) := by exact_mod_cast he
    rw [← Real.rpow_natCast (2:ℝ) ((l+1)*(w+2))] at he'
    push_cast at he'
    change b+w = n at hdeg
    simpa only [hdeg] using he'
  let q : ℝ := (2/5:ℝ)*((c:ℝ)+t+1)^2+(t:ℝ)^2/2+2*(w:ℝ)
  have hq : (mixedPacketBound c t:ℝ) ≤ (2:ℝ)^q := by simpa [q,w] using mixedPacketBound_le_exponent c t
  have hq' : q ≤ 9*(w:ℝ)^2/160+3*w := by
    have he : (w:ℝ) = 3*c+4*t := by dsimp [w]; push_cast; rfl
    have hct : (c:ℝ)+t ≤ w := by
      rw [he]
      linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) t]
    have hwr : (3:ℝ) ≤ w := by exact_mod_cast hw
    have hquad : (2/5:ℝ)*((c:ℝ)+t)^2+(t:ℝ)^2/2 ≤ 9*(w:ℝ)^2/160 := by
      rw [he]
      nlinarith only [sq_nonneg (c:ℝ), mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (Nat.cast_nonneg (α := ℝ) t)]
    dsimp only [q]
    nlinarith only [hquad,hct,hwr]
  have margin : ((k:ℝ)+1)/4+((l:ℝ)+1)*(w+2)-((k:ℝ)/4)*b-(k:ℝ)^2/4+q ≤
      -(w:ℝ)*n/320 := by
    have hw' : (3:ℝ) ≤ w := by exact_mod_cast hw
    have hk1' : (w:ℝ) ≤ 2*k+1 := by exact_mod_cast hk1
    have hk2' : (w:ℝ) ≤ 3*k := by exact_mod_cast hk2
    have hkw' : (k:ℝ)+1 ≤ w := by exact_mod_cast hkw
    have hdeg' : (b:ℝ)+w = n := by exact_mod_cast (show b+w=n from hdeg)
    have hlog' : (640:ℝ)*((l:ℝ)+3) ≤ n := by exact_mod_cast hloglin
    have hpoly' : ((l:ℝ)+1)*(w+2) ≤ 2*((l:ℝ)+1)*w := by
      nlinarith only [mul_le_mul_of_nonneg_left (show (w:ℝ)+2 ≤ 2*w by linarith)
        (show 0 ≤ (l:ℝ)+1 by positivity)]
    have hlin : ((w:ℝ)*b)/12 ≤ (k:ℝ)*b/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hk2' (Nat.cast_nonneg (α := ℝ) b)]
    have hquad : (w:ℝ)^2/16-(w:ℝ)/8 ≤ (k:ℝ)^2/4 := by
      have hs := pow_le_pow_left₀ (show 0 ≤ (w:ℝ)-1 by linarith)
        (show (w:ℝ)-1 ≤ 2*k by linarith) 2
      nlinarith only [hs]
    have hcharge : (2*(l:ℝ)+6)*(w:ℝ) ≤ (w:ℝ)*n/320 := by
      nlinarith only [mul_le_mul_of_nonneg_right hlog' (Nat.cast_nonneg (α := ℝ) w)]
    nlinarith only [hq',hkw',hpoly',hlin,hquad,hcharge,Nat.cast_nonneg (α := ℝ) w,
      congrArg (fun r : ℝ => (w:ℝ)*r) hdeg',
      mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (Nat.cast_nonneg (α := ℝ) b)]
  have hcoeff : ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark (b+w)*
      (mixedPacketBound c t:ℝ) ≤ 4 * (2:ℝ)^(-(w:ℝ)*n/320) := by
    apply (mul_le_mul hpoint hq (Nat.cast_nonneg _) (by positivity)).trans
    calc
      _ ≤ (4*(2:ℝ)^(((k:ℝ)+1)/4)) * (2:ℝ)^(((l:ℝ)+1)*(w+2)) *
          (2:ℝ)^(-((k:ℝ)/4)*b-(k:ℝ)^2/4) * (2:ℝ)^q := by gcongr
      _ = 4 * (2:ℝ)^(((k:ℝ)+1)/4+((l:ℝ)+1)*(w+2)-((k:ℝ)/4)*b-(k:ℝ)^2/4+q) := by
        rw [mul_assoc (4:ℝ),← Real.rpow_add (by norm_num : (0:ℝ)<2),
          mul_assoc (4:ℝ),← Real.rpow_add (by norm_num : (0:ℝ)<2),
          mul_assoc (4:ℝ),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) margin) (by norm_num)
  have hraw := card_hasMixedPacketOver_le b c t (P b) (hexterior b)
  change subgroupFamilyRatio (b+w) _ ≤ _
  calc
    _ ≤ ((b+w).descFactorial w:ℝ) * (Nat.card {J // P b J}:ℝ) * (mixedPacketBound c t:ℝ) /
        subgroupCountBenchmark (b+w) := by
      rw [subgroupFamilyRatio]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact_mod_cast hraw
    _ = (((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark (b+w)*
        (mixedPacketBound c t:ℝ))*subgroupFamilyRatio b (P b) := by
      rw [subgroupFamilyRatio]
      field_simp [(subgroupCountBenchmark_pos b).ne', (subgroupCountBenchmark_pos (b+w)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (familyRatio_nonneg ..)

/-- A packet of prescribed multiplicities in an ambient degree. -/
def MixedPacketAtOver (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (n c t : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (b : ℕ) (e : b+(3*c+4*t) = n), 0 < 3*c+4*t ∧ (e ▸ HasMixedPacketOver b c t (P b)) H

/-- A labelled subgroup admitting a nonempty packet over a specified exterior family. -/
def HasMixedPacketOrbitsOver (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop := ∃ c t, MixedPacketAtOver P n c t H

private theorem card_mixedPacketAtOver_le (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (b c t n : ℕ) (e : b+(3*c+4*t)=n) :
    Nat.card {H // MixedPacketAtOver P n c t H} ≤ Nat.card {H // HasMixedPacketOver b c t (P b) H} := by
  subst n
  let f (H : {H // MixedPacketAtOver P (b+(3*c+4*t)) c t H}) : {H // HasMixedPacketOver b c t (P b) H} := ⟨H.val,by
    obtain ⟨b',e,_,h'⟩ := H.property
    obtain rfl : b' = b := by omega
    exact h'⟩
  exact Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : {H // HasMixedPacketOver b c t (P b) H} => z.val) he))

private theorem mixed_packet_ratio_le_of_width_bound (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (n : ℕ) (B : ℝ) (hh : ∀ c t : Fin n,
      subgroupFamilyRatio n (MixedPacketAtOver P n c.val t.val) ≤ B) :
    subgroupFamilyRatio n (HasMixedPacketOrbitsOver P) ≤ (n:ℝ)*(n:ℝ)*B := by
  classical
  let X := {H : Subgroup (Perm (Fin n)) // (HasMixedPacketOrbitsOver P) H}
  let A (p : Fin n × Fin n) := {H : Subgroup (Perm (Fin n)) // MixedPacketAtOver P n p.1.val p.2.val H}
  have mark (H : X) : ∃ p : Fin n × Fin n, MixedPacketAtOver P n p.1.val p.2.val H.val := by
    obtain ⟨c,t,b,e,hpos,hH⟩ := H.property
    exact ⟨(⟨c,by omega⟩,⟨t,by omega⟩),b,e,hpos,hH⟩
  let enc (H : X) : Σ p, A p := ⟨(mark H).choose,H.val,(mark H).choose_spec⟩
  have hi : Function.Injective enc := fun _ _ h => Subtype.ext (congrArg (fun z : Σ p, A p => z.2.val) h)
  have hc : (Nat.card X:ℝ) ≤ ∑ p : Fin n × Fin n, (Nat.card (A p):ℝ) := by
    have h := Nat.card_le_card_of_injective enc hi
    rw [Nat.card_sigma] at h
    exact_mod_cast h
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun p _ => hh p.1 p.2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]

/-- Summing over every choice of packet multiplicities gives an exponential
forward recurrence in both parities. -/
theorem mixed_packet_recurrence_over (P : (b : ℕ) → Subgroup (Perm (Fin b)) → Prop)
    (hexterior : ∀ b J, P b J → BinaryTripleExterior J) :
    ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (HasMixedPacketOrbitsOver P) ≤
      4 * (2:ℝ)^(-(n:ℝ)/320) / n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (P m) := by
  classical
  filter_upwards [mixed_packet_deletion_over P hexterior,eventually_ge_atTop 1,
    eventually_shifted_pow_le_mul_two_rpow 0 3 (by norm_num : (0:ℝ)<1/320)] with n hrow hn hdec
  replace hdec : ((n+0:ℕ):ℝ)^3*(2:ℝ)^(-(1/320:ℝ)*n) ≤ ((0+1:ℕ):ℝ)^3*(2:ℝ)^(-((1/320:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/320:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/320:ℝ)*n/2+-(1/320)*n = -((1/320)/2)*n by ring] at h
  let A (p : Fin n × Fin n) := {H : Subgroup (Perm (Fin n)) // MixedPacketAtOver P n p.1.val p.2.val H}
  let S := ∑ m ∈ Finset.range n, subgroupFamilyRatio m (P m)
  let C := 4 * (2:ℝ)^(-(n:ℝ)/320) / (n:ℝ)^3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : 0 ≤ S := Finset.sum_nonneg (fun _ _ => familyRatio_nonneg ..)
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hdec' : (2:ℝ)^(-(n:ℝ)/320) ≤ 1/(n:ℝ)^3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm, show -(n:ℝ)/320 = -(1/320:ℝ)*n by ring]
    apply (by simpa using hdec : _ ≤ (2:ℝ)^(-((1/320:ℝ)/2)*n)).trans
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have each (p : Fin n × Fin n) : (Nat.card (A p):ℝ)/subgroupCountBenchmark n ≤ C*S := by
    by_cases h : Nonempty (A p)
    · obtain ⟨b,e,hpos,_⟩ := h.some.property
      let w := 3*p.1.val+4*p.2.val
      have raw := hrow b p.1.val p.2.val e hpos
      have hs : (Nat.card (A p):ℝ) ≤ Nat.card {H // HasMixedPacketOver b p.1.val p.2.val (P b) H} := by
        exact_mod_cast card_mixedPacketAtOver_le P b p.1.val p.2.val n e
      have ht := div_le_div_of_nonneg_right hs (subgroupCountBenchmark_pos n).le
      change (Nat.card {H // HasMixedPacketOver b p.1.val p.2.val (P b) H}:ℝ) /
        subgroupCountBenchmark (b+w) ≤ _ at raw
      rw [congrArg subgroupCountBenchmark (show b+w=n from e)] at raw
      apply ht.trans (raw.trans ?_)
      have hsmall : b < n := by omega
      have hwb : 2 ≤ w := by dsimp [w]; by_cases hp : p.1.val=0 <;> omega
      have hw' : (2:ℝ) ≤ w := by exact_mod_cast hwb
      have hrate : (2:ℝ)^(-(w:ℝ)*n/320) ≤ (2:ℝ)^(-(n:ℝ)/320)/(n:ℝ)^3 := by
        calc
          _ ≤ (2:ℝ)^(-(n:ℝ)/320 + -(n:ℝ)/320) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith only [mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) n)])
          _ ≤ _ := by
            rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
            exact (mul_le_mul_of_nonneg_left hdec' (by positivity)).trans_eq (by rw [mul_one_div])
      apply mul_le_mul _ (Finset.single_le_sum (fun m _ => familyRatio_nonneg m (P m)) (Finset.mem_range.mpr hsmall))
        (familyRatio_nonneg b (P b)) hC
      simpa only [C,mul_div_assoc] using mul_le_mul_of_nonneg_left hrate (by norm_num : (0:ℝ)≤4)
    · have : IsEmpty (A p) := not_nonempty_iff.mp h
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
      exact mul_nonneg hC hsum
  apply (mixed_packet_ratio_le_of_width_bound P n (C*S) (fun c t => each (c,t))).trans_eq
  dsimp only [C,S]
  field_simp [hn'.ne']

/-- The recurrence over all admissible exteriors is bounded by ordinary subgroup counts. -/
theorem mixed_packet_recurrence :
    ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasNativeMixedPacketOrbits ≤
      4 * (2:ℝ)^(-(n:ℝ)/320) / n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  filter_upwards [mixed_packet_recurrence_over (fun _ J => BinaryTripleExterior J) (fun _ _ h => h)] with n hn
  have hcover : subgroupFamilyRatio n HasNativeMixedPacketOrbits ≤
      subgroupFamilyRatio n (HasMixedPacketOrbitsOver (fun _ J => BinaryTripleExterior J)) := by
    apply familyRatio_mono n
    rintro H ⟨b,c,t,e,hwidth,hH⟩
    exact ⟨c,t,b,e,hwidth,hH⟩
  exact hcover.trans (hn.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun m _ => familyRatio_mono m (fun _ _ => trivial)))
    (by positivity)))

end Erdos1162

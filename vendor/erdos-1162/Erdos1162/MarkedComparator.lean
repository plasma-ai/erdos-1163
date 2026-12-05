module

public import Erdos1162.OrbitDeletion
public import Erdos1162.RemainderCount
public import Erdos1162.FixedWidthColdBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marked comparators on one fewer label

`InducesLocalAction.trans_support` composes local actions on nested supports, and
`card_compared_local_action_le_marked` converts a quotient-map comparison into a marked subgroup
count. For `w > 0` and a comparator on `w-1` labels of polynomial cost,
`subgroupFamilyRatio_le_marked_predecessor_parity` bounds the family ratio for all large `n` by a
polynomial times the marked ratio in degree `n-1`, with an additional factor `2^{-(n-1)/4}` in even
degree. `subgroupFamilyRatio_forward_of_predecessor` transfers an eventual exponential forward row
at half its decay rate.
-/

@[expose] public section

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

/-- A literal local action retains the local actions of its invariant
supports when it is realized inside a larger group. -/
theorem InducesLocalAction.trans_support {n v t : ℕ}
    {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin v))}
    {T : Subgroup (Perm (Fin t))} {u : Fin v ↪ Fin n} {j : Fin t ↪ Fin v}
    (h : InducesLocalAction H u L) (hj : InducesLocalAction L j T) :
    InducesLocalAction H (j.trans u) T := by
  constructor
  · intro g hg
    obtain ⟨l, hl⟩ := h.1 g hg
    obtain ⟨a, ha⟩ := hj.1 l.val l.property
    exact ⟨a, fun x => (hl (j x)).trans (congrArg u (ha x))⟩
  · intro a
    obtain ⟨l, hl, hla⟩ := hj.2 a
    obtain ⟨g, hg, hgl⟩ := h.2 ⟨l, hl⟩
    exact ⟨g, hg, fun x => (hgl (j x)).trans (congrArg u (hla x))⟩

/-- A quotient-map comparison can use the literal target family of the
comparator on one prescribed support. -/
theorem card_compared_local_action_le_marked {b w v D : ℕ}
    (U : Subgroup (Perm (Fin w))) (L : Subgroup (Perm (Fin v)))
    (u : Fin v ↪ Fin (b + v))
    (P : Subgroup (Perm (Fin (b + v))) → Prop)
    (hmark : ∀ H, InducesLocalAction H u L → P H)
    (hcomp : ∀ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J U) ≤ D * Nat.card (OrbitQuotientMap J L)) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ i, InducesLocalAction H i U} ≤
      (b+w).descFactorial w * (D * Nat.card {H // P H}) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b w U).trans
  apply Nat.mul_le_mul_left
  apply (Finset.sum_le_sum (fun J _ => hcomp J)).trans
  rw [← Finset.mul_sum, ← card_inducesLocalAction u L]
  apply Nat.mul_le_mul_left
  let mark : {H // InducesLocalAction H u L} → {H // P H} :=
    fun H => ⟨H.val, hmark H.val H.property⟩
  exact Nat.card_le_card_of_injective mark
    (fun _ _ h => Subtype.ext (congrArg (fun x : {H // P H} => x.val) h))

private theorem benchmark_predecessor_div_le_parity (m : ℕ) :
    subgroupCountBenchmark m / subgroupCountBenchmark (m+1) ≤
      64*((m:ℝ)+2)^3*(2:ℝ)^(-((m%2:ℕ):ℝ)/4*m) := by
  let q : ℕ := m%2
  let E : ℝ := (2:ℝ)^(-(q:ℝ)/4*m)
  have hq : q ≤ 1 := by dsimp [q]; omega
  have hb : ((m:ℝ)+1)*subgroupCountBenchmark m / subgroupCountBenchmark (m+1) ≤
      (4*(2:ℝ)^(((q:ℝ)+1)/4))*(2*((m:ℝ)+2))^3*E := by
    simpa [E, Nat.descFactorial_one, add_assoc, neg_mul, neg_div,
      show (1:ℝ)+1 = 2 by norm_num]
      using benchmark_pointing_le_of_half_difference m 1 q (by dsimp [q]; omega)
  have hpow : (2:ℝ)^(((q:ℝ)+1)/4) ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hq' : (q:ℝ) ≤ 1 := by exact_mod_cast hq
        linarith
      _ = 2 := Real.rpow_one _
  calc
    _ ≤ ((m:ℝ)+1)*subgroupCountBenchmark m / subgroupCountBenchmark (m+1) := by
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      apply le_mul_of_one_le_left (subgroupCountBenchmark_pos _).le
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    _ ≤ (4*(2:ℝ)^(((q:ℝ)+1)/4))*(2*((m:ℝ)+2))^3*E := hb
    _ ≤ (4*2)*(2*((m:ℝ)+2))^3*E := by
      gcongr
    _ = _ := by
      change (4*2)*(2*((m:ℝ)+2))^3*E = 64*((m:ℝ)+2)^3*E
      ring

/-- A comparator on one fewer label transfers the marked family bound
with an exponential saving when the ambient degree is even. -/
theorem subgroupFamilyRatio_le_marked_predecessor_parity {w D d : ℕ}
    (hw : 0 < w) (U : Subgroup (Perm (Fin w)))
    (L : Subgroup (Perm (Fin (w - 1))))
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hmark : ∀ n H, (∃ i, InducesLocalAction H i L) → P n H)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        (D * (b + 1) ^ d) * Nat.card (OrbitQuotientMap J L)) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ i, InducesLocalAction H i U) ≤
        (64*(D : ℝ)) * ((n+1:ℕ):ℝ) ^ (w+d+3) *
          (2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) *
          subgroupFamilyRatio (n - 1) (P (n - 1)) := by
  filter_upwards [eventually_ge_atTop w] with n hn
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b+w := ⟨n-w, by omega⟩
  let m := b + (w-1)
  have hm : m+1 = b+w := by dsimp [m]; omega
  have hm' : b+w-1 = m := by omega
  have hu : Fin (w-1) ↪ Fin m := Fin.castLEEmb (Nat.le_add_left _ _)
  have hc := card_compared_local_action_le_marked U L hu (P m)
    (fun H h => hmark m H ⟨hu,h⟩) (hcomp b)
  have hbench : subgroupCountBenchmark m / subgroupCountBenchmark (b+w) ≤
      64*(((b+w+1:ℕ):ℝ)^3)*(2:ℝ)^(-((m%2:ℕ):ℝ)/4*m) := by
    have hcast : (m:ℝ)+2 = ((b+w+1:ℕ):ℝ) := by
      rw [← hm]
      push_cast
      ring
    simpa only [hm,hcast] using benchmark_predecessor_div_le_parity m
  have hcost : (b+w).descFactorial w * (D * (b+1)^d) ≤ D * (b+w)^(w+d) := by
    calc
      _ ≤ (b+w)^w * (D * (b+w)^d) :=
        Nat.mul_le_mul (Nat.descFactorial_le_pow _ _)
          (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (by omega : b+1 ≤ b+w) d))
      _ = _ := by rw [pow_add]; ring
  have hpow : ((b+w:ℕ):ℝ)^(w+d) ≤ ((b+w+1:ℕ):ℝ)^(w+d) := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : b+w ≤ b+w+1) (w+d)
  have hratio : 0 ≤ subgroupFamilyRatio m (P m) := familyRatio_nonneg ..
  rw [hm']
  calc
    _ ≤ ((D : ℝ) * ((b+w:ℕ):ℝ)^(w+d) *
          Nat.card {H : Subgroup (Perm (Fin m)) // P m H}) / subgroupCountBenchmark (b+w) := by
      rw [subgroupFamilyRatio]
      apply div_le_div_of_nonneg_right _ (subgroupCountBenchmark_pos _).le
      exact_mod_cast hc.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hcost)
    _ = ((D : ℝ) * ((b+w:ℕ):ℝ)^(w+d)) *
          (subgroupCountBenchmark m / subgroupCountBenchmark (b+w)) * subgroupFamilyRatio m (P m) := by
      rw [subgroupFamilyRatio]
      field_simp [(subgroupCountBenchmark_pos m).ne', (subgroupCountBenchmark_pos (b+w)).ne']
    _ ≤ ((D : ℝ) * ((b+w+1:ℕ):ℝ)^(w+d)) *
          (64*(((b+w+1:ℕ):ℝ)^3)*(2:ℝ)^(-((m%2:ℕ):ℝ)/4*m)) * subgroupFamilyRatio m (P m) := by
      apply mul_le_mul_of_nonneg_right _ hratio
      apply mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hbench
      · exact div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le
      · positivity
    _ = _ := by rw [pow_add]; ring

/-- A comparator on one fewer label transfers the marked family bound
up to a polynomial cost. -/
theorem subgroupFamilyRatio_le_marked_predecessor {w D d : ℕ}
    (hw : 0 < w) (U : Subgroup (Perm (Fin w)))
    (L : Subgroup (Perm (Fin (w - 1))))
    (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hmark : ∀ n H, (∃ i, InducesLocalAction H i L) → P n H)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        (D * (b + 1) ^ d) * Nat.card (OrbitQuotientMap J L)) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ i, InducesLocalAction H i U) ≤
        (64*(D : ℝ)) * ((n+1:ℕ):ℝ) ^ (w+d+3) *
          subgroupFamilyRatio (n - 1) (P (n - 1)) := by
  filter_upwards [subgroupFamilyRatio_le_marked_predecessor_parity hw U L P hmark hcomp]
    with n hn
  have hexp : (2:ℝ)^(-(((n-1)%2:ℕ):ℝ)/4*((n-1:ℕ):ℝ)) ≤ 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by
        linarith [Nat.cast_nonneg (α := ℝ) ((n-1)%2)]) (Nat.cast_nonneg _))
  refine hn.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hexp)
    (familyRatio_nonneg ..)

local notation "totalSubgroupRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))) : ℝ) / subgroupCountBenchmark n

/-- A polynomial comparison with the predecessor of a family carrying
an exponential forward row preserves that row at half its rate. -/
theorem subgroupFamilyRatio_forward_of_predecessor
    (P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (p : ℕ) (D C c : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hc : 0 < c)
    (hcmp : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (Q n) ≤
        D*((n+1:ℕ):ℝ)^p*subgroupFamilyRatio (n-1) (P (n-1)))
    (hrow : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P n) ≤
        C*(2:ℝ)^(-c*(n:ℝ))/n * ∑ m ∈ Finset.range n, totalSubgroupRatio m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (Q n) ≤
        K*(2:ℝ)^(-(c/2)*(n:ℝ))/n * ∑ m ∈ Finset.range n, totalSubgroupRatio m := by
  let Z := D*C*(2:ℝ)^c
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨2*Z*(2:ℝ)^p, by positivity, ?_⟩
  have hshift : Tendsto (fun n : ℕ => n-1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun a => ⟨a+1, fun n hn => by omega⟩)
  filter_upwards [hcmp,hshift.eventually hrow,eventually_shifted_pow_le_mul_two_rpow 1 p hc,
    eventually_ge_atTop 2] with n hcmp hprev hpoly hn
  replace hpoly : ((n+1:ℕ):ℝ)^p*(2:ℝ)^(-c*n) ≤ ((1+1:ℕ):ℝ)^p*(2:ℝ)^(-(c/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*n/2+-c*n = -(c/2)*n by ring] at h
  let S (i : ℕ) := ∑ m ∈ Finset.range i, totalSubgroupRatio m
  have htot (m : ℕ) : 0 ≤ totalSubgroupRatio m :=
    div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le
  have hS (i : ℕ) : 0 ≤ S i := Finset.sum_nonneg (fun m _ => htot m)
  have hSle : S (n-1) ≤ S n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le ..)) (fun m _ _ => htot m)
  let t := (n:ℝ)
  let u := ((n-1:ℕ):ℝ)
  have ht : 0 < t := by dsimp [t]; exact_mod_cast (show 0 < n by omega)
  have hu : 0 < u := by dsimp [u]; exact_mod_cast (show 0 < n-1 by omega)
  have ht₂ : t ≤ 2*u := by dsimp [t,u]; exact_mod_cast (show n ≤ 2*(n-1) by omega)
  have hInv : 1/u ≤ 2/t := by
    apply (div_le_div_iff₀ hu ht).mpr
    simpa using ht₂
  have hshiftPow : (2:ℝ)^(-c*u) = (2:ℝ)^c * (2:ℝ)^(-c*t) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp [u,t]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  change subgroupFamilyRatio (n-1) (P (n-1)) ≤ C*(2:ℝ)^(-c*u)/u * S (n-1) at hprev
  rw [hshiftPow] at hprev
  calc
    _ ≤ D*((n+1:ℕ):ℝ)^p*subgroupFamilyRatio (n-1) (P (n-1)) := hcmp
    _ ≤ D*((n+1:ℕ):ℝ)^p*(C*((2:ℝ)^c*(2:ℝ)^(-c*t))/u*S (n-1)) :=
      mul_le_mul_of_nonneg_left hprev (by positivity)
    _ = Z*(((n+1:ℕ):ℝ)^p*(2:ℝ)^(-c*t))*(1/u)*S (n-1) := by
      dsimp [Z]
      ring
    _ ≤ Z*((2:ℝ)^p*(2:ℝ)^(-(c/2)*t))*(2/t)*S n := by
      apply mul_le_mul _ hSle (hS (n-1)) (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left _ hZ) hInv (by positivity) (by positivity)
      simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using hpoly
    _ = _ := by dsimp [S,t]; ring

end Erdos1162

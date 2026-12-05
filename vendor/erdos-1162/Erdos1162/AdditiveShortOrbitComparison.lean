module

public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.MultiplicativeShortOrbitComparison
public import Erdos1162.RemainderCount
import Mathlib.Tactic.Ring

/-!
# Additive comparison with a shorter orbit action

For `U ≤ S_w` and `V ≤ S_v` with `v + 2 ≤ w`, write `q(J,L)` for the number of epimorphisms from `J`
onto quotients of `L`, summed over normal denominators. Assume `q(J,U) ≤ D 2^(a b) + q(J,V)` for
every `b` and `J ≤ S_b`, where `D,a ≥ 0` and `1/4 ≤ ⌊w/2⌋/4 - a`. Then
`additive_short_orbit_comparison_forward_row` eventually bounds the family ratio for inducing `U` on
a labelled support by `K 2^(-n/256)/n` times the sum of all-subgroup family ratios in smaller
degrees.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)
local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))

/-- Additive comparison to a short action and a weighted exterior count.
Both terms charge strictly smaller degrees, in either ambient parity. -/
theorem additive_short_orbit_comparison_forward_row {w v : ℕ}
    (hv : v+2 ≤ w) (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v)))
    (D a : ℝ) (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/4 ≤ ((w/2:ℕ):ℝ)/4-a)
    (hcomp : ∀ b (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      D*(2:ℝ)^(a*b) + Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨A,hA,hleft⟩ := shifted_short_orbit_pointing_budget (v := 0) (Nat.zero_le w)
    D a (1/8) hD ha (by norm_num) (by simpa only [Nat.sub_zero, show (2:ℝ)*(1/8)=1/4 by norm_num] using hmargin)
  have hgap : 1 ≤ (w-v)/2 := by omega
  have hgapR : (1:ℝ) ≤ ((w-v)/2:ℕ) := by exact_mod_cast hgap
  obtain ⟨B,hB,hright⟩ := shifted_short_orbit_pointing_budget (show v ≤ w by omega)
    1 0 (1/8) (by norm_num) le_rfl (by norm_num) (by linarith)
  simp only [show (1/8:ℝ)/2=1/16 by norm_num] at hleft hright
  have hrow : ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        (A+B)*(2:ℝ)^(-(1/16:ℝ)*b)*(totalRatio b+totalRatio (b+v)) := by
    classical
    filter_upwards [hleft,hright] with b hb hc
    simp only [zero_mul,Real.rpow_zero,mul_one] at hc
    have hs := Finset.sum_le_sum (fun J (_ : J ∈ (Finset.univ : Finset (Subgroup (Perm (Fin b))))) => hcomp b J)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at hs
    have htail : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤ subgroupCount (b+v) := by
      have h := orbitQuotientMap_tail_le b v 0 0 V
      rw [show b+(0+1)*v=b+v by norm_num] at h
      simp only [pow_zero,one_mul,zero_le,ite_true] at h
      exact_mod_cast h
    have hpre : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*subgroupCount b+subgroupCount (b+v)) := by
      apply (show _ ≤ ((b+w).descFactorial w:ℝ)*
        ∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J U):ℝ) by
        exact_mod_cast card_subgroups_with_local_action_le_sum b w U).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_comm (D*(2:ℝ)^(a*b))]
      exact hs.trans (add_le_add le_rfl htail)
    rw [subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hpre (subgroupCountBenchmark_pos _).le).trans
    rw [mul_add,add_div]
    have hb' : ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b)*subgroupCount b) /
        subgroupCountBenchmark (b+w) ≤ A*(2:ℝ)^(-(1/16:ℝ)*b)*totalRatio b := by
      simpa only [Nat.add_zero,mul_assoc] using hb
    apply (add_le_add hb' hc).trans
    rw [mul_add,add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (familyRatio_nonneg ..))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (familyRatio_nonneg ..))
  refine ⟨2*(A+B),by positivity,?_⟩
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hrow, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 0 1 (c := 1/128) (by norm_num)] with n hn hnge hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  have hnb : b+w=n := by dsimp [b]; omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sum_le (m : ℕ) (hm : m < n) : totalRatio m ≤ ∑ j ∈ Finset.range n, totalRatio j :=
    Finset.single_le_sum (f := totalRatio) (fun j _ => familyRatio_nonneg j _) (Finset.mem_range.mpr hm)
  have hsum : totalRatio b+totalRatio (b+v) ≤ 2*(∑ j ∈ Finset.range n,totalRatio j) := by
    rw [two_mul]
    exact add_le_add (sum_le b (by omega)) (sum_le (b+v) (by omega))
  have hexp : (2:ℝ)^(-(1/16:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (n:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast (show n ≤ 2*b by omega)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hnpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb] at hn
  apply hn.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) (add_nonneg hA hB)) hsum
    (add_nonneg (familyRatio_nonneg ..) (familyRatio_nonneg ..)) (by positivity)).trans_eq
  ring

end Erdos1162

/-- info: 'Erdos1162.additive_short_orbit_comparison_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.additive_short_orbit_comparison_forward_row

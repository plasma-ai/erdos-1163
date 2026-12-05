module

public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.MarkedComparator
import all Erdos1162.MarkedComparator
import Mathlib.Tactic.Ring

/-!
# Odd forward bounds from labelled even predecessors

`OddFamilyPolynomialForwardBound` requires, for every `k`, a constant `C` bounding the odd-degree
family ratio eventually by `C/(n+1)^k` times one plus the sum of all ratios in smaller degrees.
`odd_family_polynomial_of_predecessor_card_le` transfers an even forward bound for `P` to an odd
family whose count is eventually at most `D·(n+1)^p` times the count of `P` in degree `n-1`, and
`native_odd_zero_defect_marker_counts` shows that an odd zero-defect marker profile has exactly one
orbit of size one or three.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- An odd forward row uses only the subgroup ratios in strictly smaller degrees. -/
def OddFamilyPolynomialForwardBound (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Odd n →
    subgroupFamilyRatio n (P n) ≤ C/((n+1:ℕ):ℝ)^k *
      (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True))

/-- A labelled predecessor code with a polynomial cost transfers an even
forward bound to the odd source family. -/
theorem odd_family_polynomial_of_predecessor_card_le
    (P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) (D p : ℕ)
    (hcard : ∀ᶠ n : ℕ in atTop, Odd n →
      Nat.card {H : Subgroup (Perm (Fin n)) // Q n H} ≤
        D*(n+1)^p*Nat.card {J : Subgroup (Perm (Fin (n-1))) // P (n-1) J})
    (hP : EvenFamilyPolynomialForwardBound P) : OddFamilyPolynomialForwardBound Q := by
  apply odd_forward_row_of_even_predecessor
    (fun n => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (P n)) (fun n => subgroupFamilyRatio n (Q n))
    (fun n => familyRatio_nonneg n _) (p+3) (64*(D:ℝ)) (by positivity) ?_ hP
  filter_upwards [hcard,eventually_ge_atTop 1] with n hcard hn hodd
  let m := n-1
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hm : m+1 = n := Nat.sub_add_cancel hn
  have hparity : m % 2 = 0 := by
    obtain ⟨i,hi⟩ := hodd
    dsimp [m]
    omega
  have hshift : (m:ℝ)+2 = N := by
    have h : ((m+1:ℕ):ℝ) = n := by exact_mod_cast hm
    push_cast at h
    dsimp [N]
    push_cast
    linarith only [h]
  have hbench := benchmark_predecessor_div_le_parity m
  rw [hm,hparity,hshift] at hbench
  simp only [Nat.cast_zero,zero_div,neg_zero,zero_mul,Real.rpow_zero,mul_one] at hbench
  have hB := subgroupCountBenchmark_pos n
  have hBm := subgroupCountBenchmark_pos m
  have hcount : (Nat.card {H : Subgroup (Perm (Fin n)) // Q n H}:ℝ) ≤
      (D:ℝ)*N^p*(Nat.card {J : Subgroup (Perm (Fin m)) // P m J}:ℝ) := by
    dsimp only [m,N]
    exact_mod_cast hcard hodd
  calc
    _ ≤ (D:ℝ)*N^p*(Nat.card {J : Subgroup (Perm (Fin m)) // P m J}:ℝ) /
          subgroupCountBenchmark n := by
      unfold subgroupFamilyRatio
      exact div_le_div_of_nonneg_right hcount hB.le
    _ = (D:ℝ)*N^p*(subgroupCountBenchmark m / subgroupCountBenchmark n) *
          subgroupFamilyRatio m (P m) := by
      unfold subgroupFamilyRatio
      field_simp [hB.ne',hBm.ne']
    _ ≤ (D:ℝ)*N^p*(64*N^3)*subgroupFamilyRatio m (P m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbench (by positivity))
        (familyRatio_nonneg ..)
    _ = _ := by rw [pow_add]; ring

/-- The odd zero-defect marker profile has exactly one exceptional orbit. -/
theorem native_odd_zero_defect_marker_counts {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (hn : Odd n) (hfit : FitsNativeMarkerProfile H) (hzero : ¬ HasNativePositiveMarkerDefect H) :
    (actualOrbitCount H 1 = 1 ∧ actualOrbitCount H 3 = 0) ∨
      (actualOrbitCount H 1 = 0 ∧ actualOrbitCount H 3 = 1) := by
  have hnot : ¬ 1 ≤ (actualOrbitCount H 3 + actualOrbitCount H 1 - n % 2) / 2 :=
    fun h => hzero ⟨hfit,h⟩
  have hparity := hfit.orbitCount_modEq
  change n % 2 = (actualOrbitCount H 3 + actualOrbitCount H 1) % 2 at hparity
  obtain ⟨a,ha⟩ := hn
  omega

end Erdos1162

/-- info: 'Erdos1162.odd_family_polynomial_of_predecessor_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_family_polynomial_of_predecessor_card_le

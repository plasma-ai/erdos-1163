module

public import Erdos1162.EvenPrimitivePredecessor
public import Erdos1162.OddPrimitivePredecessor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward rows for bounded nonabelian primitive actions

`HasNonabelianPrimitiveAction U` says that a local action is primitive with a nonabelian minimal
normal subgroup, and `HasBoundedNonabelianPrimitiveAction c` marks such an action of width at least
13 and below the cutoff `c`. For every `k`, `bounded_nonabelian_primitive_even_forward_row` bounds
the family ratio of this family, for all large even `n`, by `K / (n + 1)^k` times one plus the sum
of the total ratios in degrees below `n`, and `bounded_nonabelian_primitive_forward_row` gives the
same bound for all large `n` of either parity, assuming `EvenRemainderHasPolynomialForwardBounds`.
-/

public section

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- The literal local action is primitive with a nonabelian minimal normal subgroup. -/
@[expose] def HasNonabelianPrimitiveAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  IsPreprimitive U (Fin w) ∧ ∃ M : Subgroup U, M.Normal ∧
    (∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧ ¬ IsMulCommutative M

/-- A marked primitive action of width from thirteen up to the given cutoff. -/
@[expose] def HasBoundedNonabelianPrimitiveAction (c : ℕ) {n : ℕ}
    (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, 13 ≤ w ∧ w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasNonabelianPrimitiveAction U ∧ ∃ u, InducesLocalAction H u U

private theorem even_primitive_row_polynomial
    (a q : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) (k : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ᶠ n : ℕ in atTop, Even n →
      q n ≤ C*(2:ℝ)^(-(1/16:ℝ)*n)/n*∑ m ∈ Finset.range n, a m) :
    ∀ᶠ n : ℕ in atTop, Even n →
      q n ≤ (C*(2:ℝ)^k)/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, a m) := by
  filter_upwards [hrow, eventually_ge_atTop 1,
    eventually_shifted_pow_le_mul_two_rpow 1 k (show (0:ℝ) < 1/16 by norm_num)]
    with n hn h₁ hp heven
  replace hp : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-(1/16:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/16:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/16:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/16:ℝ)*n/2+-(1/16:ℝ)*n = -((1/16:ℝ)/2)*n by ring] at h
  let B : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := ∑ m ∈ Finset.range n, a m
  have hB : 0 < B := by dsimp only [B]; positivity
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ => ha m)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have ht : (2:ℝ)^(-((1/16:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp' : B*(2:ℝ)^(-(1/16:ℝ)*n) ≤ (2:ℝ)^k := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2^k) ht)
    simpa only [B,Nat.reduceAdd,Nat.cast_ofNat] using hp
  have hdiv : (2:ℝ)^(-(1/16:ℝ)*n) ≤ (2:ℝ)^k/B := by
    apply (le_div_iff₀ hB).mpr
    rwa [mul_comm]
  have hcoeff : C*(2:ℝ)^(-(1/16:ℝ)*n)/n ≤ (C*(2:ℝ)^k)/B := by
    rw [mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hnR) hC).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hC
  exact (hn heven).trans (mul_le_mul hcoeff (le_add_of_nonneg_left zero_le_one) hS (by positivity))

private theorem fixed_nonabelian_primitive_even_forward_row {w : ℕ}
    (hw : 13 ≤ w) (U : Subgroup (Perm (Fin w))) (hU : HasNonabelianPrimitiveAction U)
    (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  obtain ⟨hU,M,hM,hmin,hnc⟩ := hU
  let := hM
  let x : Fin w := ⟨0,by omega⟩
  obtain ⟨C,hC,hCbound⟩ := primitive_nonabelian_minimal_normal_even_ambient_row U hU x M hmin hnc
  refine ⟨C*(2:ℝ)^k,by positivity,?_⟩
  exact even_primitive_row_polynomial (fun n => subgroupFamilyRatio n (fun _ => True))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U))
    (fun m => familyRatio_nonneg m _) k C hC hCbound

private theorem fixed_nonabelian_primitive_forward_row {w : ℕ}
    (hw : 13 ≤ w) (U : Subgroup (Perm (Fin w))) (hU : HasNonabelianPrimitiveAction U)
    (heven : EvenRemainderHasPolynomialForwardBounds) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  obtain ⟨C,hC,hCbound⟩ := fixed_nonabelian_primitive_even_forward_row hw U hU k
  obtain ⟨hU,M,hM,hmin,hnc⟩ := hU
  let := hM
  let x : Fin w := ⟨0,by omega⟩
  let a (n : ℕ) := subgroupFamilyRatio n (fun _ => True)
  let q (n : ℕ) := subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U)
  have ha (n : ℕ) : 0 ≤ a n := familyRatio_nonneg n _
  obtain ⟨D,hD,hDbound⟩ :=
    primitive_nonabelian_minimal_normal_odd_ambient_row hw U hU x M hmin hnc heven k
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hCbound,hDbound] with n hCbound hDbound
  let B : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1+∑ m ∈ Finset.range n, a m
  have hB : 0 < B := by dsimp only [B]; positivity
  have hS : 0 ≤ S := add_nonneg zero_le_one (Finset.sum_nonneg (fun m _ => ha m))
  change q n ≤ (C+D)/B*S
  rcases Nat.even_or_odd n with hn | hn
  · exact (hCbound hn).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) hB.le) hS)
  · exact (hDbound hn).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) hB.le) hS)

private theorem bounded_nonabelian_primitive_forward_row_of (c k : ℕ) (P : ℕ → Prop)
    (hrow : ∀ (w : ℕ) (_ : 13 ≤ w) (U : Subgroup (Perm (Fin w))),
      HasNonabelianPrimitiveAction U → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, P n →
        subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
          K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, P n →
      subgroupFamilyRatio n (HasBoundedNonabelianPrimitiveAction c) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // 13 ≤ w.val ∧ HasNonabelianPrimitiveAction U}
  let : Fintype T := Fintype.ofFinite _
  let Marked (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK h_t using fun t : T => hrow t.1.val t.2.property.1 t.2.val t.2.property.2
  refine ⟨∑ t, K t, Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr h_t] with n hn hp
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedNonabelianPrimitiveAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // Marked t H}
  have hmark (H : Src) : ∃ t : T, Marked t H.val := by
    obtain ⟨w,hw,hc,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hc⟩,⟨U,hw,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := by
    intro H J h
    exact Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t hp)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div]
  rfl

/-- The even-degree comparison counts the entire bounded primitive family
before any estimate on the rest of the even-degree remainder. -/
theorem bounded_nonabelian_primitive_even_forward_row (c k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      subgroupFamilyRatio n (HasBoundedNonabelianPrimitiveAction c) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :=
  bounded_nonabelian_primitive_forward_row_of c k Even fun _ hw U hU =>
    fixed_nonabelian_primitive_even_forward_row hw U hU k

/-- The fixed-action bounds sum over every eligible literal action below
the cutoff. The earlier-degree sum stays inside the recurrence. -/
theorem bounded_nonabelian_primitive_forward_row (c k : ℕ)
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedNonabelianPrimitiveAction c) ≤
        K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) := by
  obtain ⟨K,hK,hrow⟩ := bounded_nonabelian_primitive_forward_row_of c k (fun _ => True) fun _ hw U hU => by
    obtain ⟨K,hK,hrow⟩ := fixed_nonabelian_primitive_forward_row hw U hU heven k
    exact ⟨K,hK,hrow.mono fun _ hn _ => hn⟩
  exact ⟨K,hK,hrow.mono fun _ hn => hn trivial⟩

/-- info: 'Erdos1162.bounded_nonabelian_primitive_even_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_nonabelian_primitive_even_forward_row

/-- info: 'Erdos1162.bounded_nonabelian_primitive_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_nonabelian_primitive_forward_row

end Erdos1162

module

public import Erdos1162.SemisimpleCoverDeletion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Forward rows for strict semisimple covers

`HasStrictSemisimpleCover U` requires `U ⧸ M` to be an image of a permutation group of degree below
`2⌊w/2⌋` for a normal subgroup `M` with a direct power decomposition, where `w` is the degree of
`U`. A primitive `U` with `A_w ≰ U` and a nonabelian minimal normal subgroup admits a cover if a
point stabilizer preserves one to three other points setwise. Assuming `|Sub(S_n)| ≤ 2^((1/16+δ)n²)`
eventually for every `δ > 0`, bounded-width cover actions have eventual family ratio at most
`K 2^(-n/256)/n` times the sum of earlier total ratios.
-/

public section

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- The local action has a quotient by a semisimple normal subgroup covered
by a group on strictly fewer labels than the even part of the action degree. -/
def HasStrictSemisimpleCover {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (M : Subgroup U) (_ : M.Normal), Nonempty (DirectPowerDecomposition M) ∧
    ∃ (v : ℕ), v < 2*(w/2) ∧ ∃ (C : Subgroup (Perm (Fin v))) (p : C →* U ⧸ M), Function.Surjective p

/-- Construct a strict cover from its semisimple kernel and quotient map. -/
theorem HasStrictSemisimpleCover.of_quotient_cover {w v : ℕ} (U : Subgroup (Perm (Fin w)))
    (M : Subgroup U) [M.Normal] (D : DirectPowerDecomposition M)
    (hv : v < 2*(w/2)) (C : Subgroup (Perm (Fin v))) (p : C →* U ⧸ M)
    (hp : Function.Surjective p) : HasStrictSemisimpleCover U :=
  ⟨M,inferInstance,⟨D⟩,v,hv,C,p,hp⟩

/-- A nonempty invariant set of at most three points outside a point fixed
by its stabilizer gives a strict cover, including at odd degree. -/
theorem hasStrictSemisimpleCover_of_small_suborbit {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (hproper : ¬ alternatingGroup (Fin w) ≤ U) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (x : Fin w) (s : Set (Fin w))
    (hxs : x ∉ s) (hpos : 0 < s.ncard) (hsmall : s.ncard ≤ 3)
    (hstable : ∀ g : stabilizer U x, (g.val : U) • s = s) : HasStrictSemisimpleCover U := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  obtain ⟨C,p,hp⟩ := quotient_has_small_suborbit_comparator U M hU hproper x s hxs hsmall hstable
  have hw : 2 ≤ w := by
    have h := Set.ncard_le_card (insert x s)
    rw [Set.ncard_insert_of_notMem hxs, Nat.card_fin] at h
    omega
  exact ⟨M,inferInstance,nonempty_directPowerDecomposition_of_minimal M hnc hmin,
    w-(s.ncard+1),by omega,C,p,hp⟩

/-- A subgroup has a marked local action below the specified cutoff with
a strict semisimple quotient cover. -/
@[expose] def HasBoundedSemisimpleCoverAction (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasStrictSemisimpleCover U ∧ ∃ u, InducesLocalAction H u U

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem count_ratio_eq_totalRatio (n : ℕ) :
    (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n = totalRatio n := by
  simp [subgroupFamilyRatio]

/-- An exponentially small deletion coefficient gives a forward row on earlier degrees. -/
theorem forward_row_of_strict_quotient_recurrence {w : ℕ} (hw : 0 < w)
    (U : Subgroup (Perm (Fin w))) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b)) :
    ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  filter_upwards [(tendsto_sub_atTop_nat w).eventually hrow, eventually_ge_atTop (2*w),
    eventually_shifted_pow_le_mul_two_rpow 0 1 (show (0 : ℝ) < 1/128 by norm_num)]
    with n hn hsize hdecay
  replace hdecay : ((n+0:ℕ):ℝ)^1*(2:ℝ)^(-(1/128:ℝ)*n) ≤
      ((0+1:ℕ):ℝ)^1*(2:ℝ)^(-((1/128:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hdecay (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/128:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/128:ℝ)*n/2+-(1/128)*n = -((1/128)/2)*n by ring] at h
  let b := n-w
  have hnb : b+w = n := by dsimp [b]; omega
  have hbn : b < n := by dsimp [b]; omega
  have hb : n ≤ 2*b := by dsimp [b]; omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum : totalRatio b ≤ ∑ m ∈ Finset.range n, totalRatio m :=
    Finset.single_le_sum (f := totalRatio) (fun m _ => familyRatio_nonneg m _)
      (Finset.mem_range.mpr hbn)
  have hexp : (2:ℝ)^(-(1/64:ℝ)*b) ≤ (2:ℝ)^(-(1/128:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  have hrate : (2:ℝ)^(-(1/128:ℝ)*n) ≤ (2:ℝ)^(-(1/256:ℝ)*n)/n := by
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    norm_num at hdecay ⊢
    exact hdecay
  change subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤ _ at hn
  rw [hnb,count_ratio_eq_totalRatio] at hn
  apply hn.trans
  rw [mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp.trans hrate) hK) hsum
    (familyRatio_nonneg ..) (by positivity)

theorem strict_semisimple_cover_forward_row {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (hU : HasStrictSemisimpleCover U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨M,hM,⟨D⟩,v,hv,C,p,hp⟩ := hU
  let := hM
  have hw : 0 < w := by omega
  obtain ⟨K,hK,hrow⟩ := semisimple_cover_strict_recurrence U M D C p hp hv hcoarse
  exact ⟨K,hK,forward_row_of_strict_quotient_recurrence hw U hK hrow⟩

/-- Sum the strict rows over the finite menu of actual local actions
below the cutoff. The recurrence uses the full subgroup counts at earlier degrees. -/
theorem bounded_semisimple_cover_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedSemisimpleCoverAction c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // HasStrictSemisimpleCover U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => strict_semisimple_cover_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedSemisimpleCoverAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := by
    intro H J he
    apply Subtype.ext
    exact congrArg (fun x : Σ t : T, Rows t => x.2.val) he
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162

/-- info: 'Erdos1162.bounded_semisimple_cover_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_semisimple_cover_forward_row

/-- info: 'Erdos1162.hasStrictSemisimpleCover_of_small_suborbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.hasStrictSemisimpleCover_of_small_suborbit

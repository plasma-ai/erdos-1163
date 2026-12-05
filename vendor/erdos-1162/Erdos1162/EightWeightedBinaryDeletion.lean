module

public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.MarkedExteriorHotTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cold-hot deletion for weighted binary eight-point actions

For `U ≤ S₈`, suppose some `V ≤ S₅` and constant `D` give
`|OrbitQuotientMap J U| ≤ D 2^((51/200)b) |OrbitQuotientMap J V|` for all `J ≤ S_b` for which
`BinaryCharacterHotExterior (Nat.card U) J` fails. Assume `|Sub(S_n)| ≤ 2^((1/16 + δ)n²)` eventually
for every `δ > 0`. The family ratio of subgroups with marked local action `U` is eventually bounded
by a constant times `2^(-n/256)/n` times the sum of unrestricted ratios below `n`
(`eight_weighted_binary_cold_forward_row`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "subgroupCount" => fun n : ℕ => Nat.card (Subgroup (Perm (Fin n)))
local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private def FiveQuotientHot (V : Subgroup (Perm (Fin 5))) {b : ℕ}
    (J : Subgroup (Perm (Fin b))) : Prop :=
  (2:ℝ)^((2/3:ℝ)*b) ≤ (Nat.card (OrbitQuotientMap J V):ℝ)

private theorem five_quotient_hot_card_le_moment (V : Subgroup (Perm (Fin 5))) (b : ℕ) :
    (Nat.card {J : Subgroup (Perm (Fin b)) // FiveQuotientHot V J}:ℝ) ≤
      ∑ J : Subgroup (Perm (Fin b)),
        if (2:ℝ)^((2/3:ℝ)*b) ≤ (Nat.card (OrbitQuotientMap J V):ℝ) then
          (Nat.card (OrbitQuotientMap J V):ℝ) else 0 := by
  classical
  let Exterior := Subgroup (Perm (Fin b))
  let Hot := {J : Exterior // FiveQuotientHot V J}
  let e : Hot ↪ Exterior := ⟨Subtype.val,Subtype.val_injective⟩
  let weight (J : Exterior) : ℝ := Nat.card (OrbitQuotientMap J V)
  let contribution (J : Exterior) : ℝ := if (2:ℝ)^((2/3:ℝ)*b) ≤ weight J then weight J else 0
  change (Nat.card Hot:ℝ) ≤ ∑ J : Exterior, contribution J
  calc
    _ = ∑ _J : Hot, (1:ℝ) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    _ ≤ ∑ J : Hot, contribution J.val := by
      apply Finset.sum_le_sum
      intro J _
      dsimp only [contribution]
      have hweight : (2:ℝ)^((2/3:ℝ)*b) ≤ weight J.val := J.property
      rw [ite_eq_left hweight]
      exact (Real.one_le_rpow (by norm_num) (by positivity)).trans hweight
    _ = ∑ J ∈ (Finset.univ : Finset Hot).map e, contribution J := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro J _ _
      dsimp only [contribution,weight]
      split_ifs <;> positivity)

private def EightWeightedHot (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 5)))
    {b : ℕ} (J : Subgroup (Perm (Fin b))) : Prop :=
  BinaryCharacterHotExterior (Nat.card U) J ∨ FiveQuotientHot V J

private theorem eight_weighted_hot_eventually
    (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 5)))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (subgroupCount n:ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      (Nat.card {J : Subgroup (Perm (Fin b)) // EightWeightedHot U V J}:ℝ) ≤
        (2:ℝ)^((1/16-ε)*(b:ℝ)^2) := by
  classical
  obtain ⟨δ,hδ,hbinary⟩ := binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse
  obtain ⟨η,hη,hquotient⟩ := exists_eventually_sum_card_orbitQuotientMap_le hcoarse 5 V
    (σ := 2/3) (by norm_num)
  let ε := min δ η / 2
  have hε : 0 < ε := by dsimp only [ε]; exact half_pos (lt_min hδ hη)
  have hεδ : 2*ε ≤ δ := by dsimp only [ε]; linarith only [min_le_left δ η]
  have hεη : 2*ε ≤ η := by dsimp only [ε]; linarith only [min_le_right δ η]
  refine ⟨ε,hε,?_⟩
  filter_upwards [hbinary,hquotient,eventually_ge_atTop (max 1 ⌈1/ε⌉₊)] with b hbin hquo hb
  rw [Nat.cast_sum,Finset.sum_filter] at hquo
  let Exterior := Subgroup (Perm (Fin b))
  let Binary := {J : Exterior // BinaryCharacterHotExterior (Nat.card U) J}
  let Comparison := {J : Exterior // FiveQuotientHot V J}
  let Hot := {J : Exterior // EightWeightedHot U V J}
  let mark (J : Hot) : Binary ⊕ Comparison :=
    if h : BinaryCharacterHotExterior (Nat.card U) J.val then Sum.inl ⟨J.val,h⟩
    else Sum.inr ⟨J.val,J.property.resolve_left h⟩
  have hmark (J : Hot) : Sum.elim (Subtype.val : Binary → Exterior) (Subtype.val : Comparison → Exterior)
      (mark J) = J.val := by
    dsimp only [mark]
    split_ifs <;> rfl
  have hcard : (Nat.card Hot:ℝ) ≤ (Nat.card Binary:ℝ)+Nat.card Comparison := by
    have hinj : Function.Injective mark := by
      intro J K h
      apply Subtype.ext
      calc
        J.val = Sum.elim (Subtype.val : Binary → Exterior) (Subtype.val : Comparison → Exterior)
          (mark J) := (hmark J).symm
        _ = Sum.elim (Subtype.val : Binary → Exterior) (Subtype.val : Comparison → Exterior)
          (mark K) := by rw [h]
        _ = K.val := hmark K
    have h := Nat.card_le_card_of_injective mark hinj
    rw [Nat.card_sum] at h
    exact_mod_cast h
  have hbound (x : ℝ) (hx : 2*ε ≤ x) :
      (2:ℝ)^((1/16-x)*(b:ℝ)^2) ≤ (2:ℝ)^((1/16-2*ε)*(b:ℝ)^2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast (le_max_left 1 ⌈1/ε⌉₊).trans hb
  have hbε : 1/ε ≤ (b:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈1/ε⌉₊).trans hb)
  have hlin : 1 ≤ (b:ℝ)*ε := (div_le_iff₀ hε).mp hbε
  have hsq : 1 ≤ ε*(b:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg (α := ℝ) b)
    nlinarith only [h,hb1]
  change (Nat.card Hot:ℝ) ≤ _
  calc
    _ ≤ (2:ℝ)^((1/16-2*ε)*(b:ℝ)^2)+(2:ℝ)^((1/16-2*ε)*(b:ℝ)^2) := by
      apply hcard.trans
      exact add_le_add (hbin.trans (hbound δ hεδ))
        ((five_quotient_hot_card_le_moment V b).trans (hquo.trans (hbound η hεη)))
    _ = (2:ℝ)^(1+(1/16-2*ε)*(b:ℝ)^2) := by
      rw [Real.rpow_add (by norm_num),Real.rpow_one]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hsq])

/-- The cold eight-point action costs one binary character over a five-label
comparator. The two hot exterior tails supply the same forward rate. -/
theorem eight_weighted_binary_cold_forward_row
    (U : Subgroup (Perm (Fin 8))) (V : Subgroup (Perm (Fin 5))) (D : ℝ) (hD : 0 ≤ D)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      ¬ BinaryCharacterHotExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((51/200:ℝ)*b)*Nat.card (OrbitQuotientMap J V))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (subgroupCount n:ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  apply local_action_forward_row_of_cold_hot (w := 8) (v := 0) (by decide) U
    (fun _ => EightWeightedHot U V) (eight_weighted_hot_eventually U V hcoarse)
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget 8 D (553/600) hD (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbudget] with b hb
  let Exterior := Subgroup (Perm (Fin b))
  let Cold := {J : Exterior // ¬ EightWeightedHot U V J}
  let : Fintype Cold := Fintype.ofFinite _
  have hpointed :
      (Nat.card {H : Subgroup (Perm (Fin (b+8))) //
        MarkedLocalActionOver U (fun J => ¬ EightWeightedHot U V J) H}:ℝ) ≤
        ((b+8).descFactorial 8:ℝ)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
    exact_mod_cast card_subgroups_with_local_action_over_le_sum b 8 U (fun J => ¬ EightWeightedHot U V J)
  have hfibre (J : Cold) : (Nat.card (OrbitQuotientMap J.val U):ℝ) ≤ D*(2:ℝ)^((553/600:ℝ)*b) := by
    have hbinary : ¬ BinaryCharacterHotExterior (Nat.card U) J.val := fun h => J.property (Or.inl h)
    have hquotient : ¬ FiveQuotientHot V J.val := fun h => J.property (Or.inr h)
    calc
      _ ≤ D*(2:ℝ)^((51/200:ℝ)*b)*Nat.card (OrbitQuotientMap J.val V) := hcomp b J.val hbinary
      _ ≤ D*(2:ℝ)^((51/200:ℝ)*b)*(2:ℝ)^((2/3:ℝ)*b) :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hquotient) (by positivity)
      _ = _ := by
        have h : (51/200:ℝ)*b+(2/3:ℝ)*b = (553/600:ℝ)*b := by ring
        rw [mul_assoc,← Real.rpow_add (by norm_num),h]
  have hsum : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ)) ≤
      D*(2:ℝ)^((553/600:ℝ)*b)*subgroupCount b := by
    calc
      _ ≤ ∑ _J : Cold, D*(2:ℝ)^((553/600:ℝ)*b) := Finset.sum_le_sum (fun J _ => hfibre J)
      _ = D*(2:ℝ)^((553/600:ℝ)*b)*Nat.card Cold := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.card_le_card_of_injective (Subtype.val : Cold → Exterior) Subtype.val_injective)
        (by positivity)
  rw [subgroupFamilyRatio]
  change _ ≤ K*(2:ℝ)^(-(1/64:ℝ)*b)*((subgroupCount b:ℝ)/subgroupCountBenchmark b)
  apply (div_le_div_of_nonneg_right
    (hpointed.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
    (subgroupCountBenchmark_pos _).le).trans
  have hrate : ((((8/2:ℕ):ℝ)/4-(553/600:ℝ))/2) = (47/1200:ℝ) := by norm_num
  apply (by simpa only [hrate,mul_assoc] using hb :
    _ ≤ K*(2:ℝ)^(-(47/1200:ℝ)*b)*((subgroupCount b:ℝ)/subgroupCountBenchmark b)).trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [Nat.cast_nonneg (α := ℝ) b]

/-- info: 'Erdos1162.eight_weighted_binary_cold_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eight_weighted_binary_cold_forward_row

end Erdos1162

module

public import Erdos1162.CanonicalBinaryWordCount
public import Erdos1162.PGroupAbelianQuotient
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Erdos1162.PGroupSubgroupCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abelian columns of a subdirect quotient word

`factorSplit` separates the abelian and nonabelian columns, and `card_subdirect_le_split` bounds the
subdirect count by the size of the split family. Suppose each column is a quotient of a permutation
2-group of the indicated degree. Then `card_abelianBlock_le` bounds the product order of the abelian
columns by `2^⌊a/2⌋` for their total degree `a`, and if all columns are abelian with total degree
`b`, `card_subdirect_all_abelian` bounds the subdirect count by `2^(b²/16 + b log₂(b+2) + 4)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators

namespace Erdos1162.AbelianQuotientWord

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

/-- Commutativity of an actual quotient column. -/
def IsAbelian (i : Fin t) : Prop := ∀ x y : F i, x * y = y * x

abbrev AbelianIndex := {i : Fin t // IsAbelian F i}
abbrev NonabelianIndex := {i : Fin t // ¬ IsAbelian F i}

abbrev AbelianFactor (i : AbelianIndex F) := F i.val

instance (i : AbelianIndex F) : CommGroup (AbelianFactor F i) :=
  { (inferInstance : Group (F i.val)) with mul_comm := i.property }

abbrev AbelianBlock := ∀ i : AbelianIndex F, AbelianFactor F i

/-- Collect the original abelian quotient columns in a single product. -/
def factorSplit : (∀ i, F i) ≃* (∀ i : NonabelianIndex F, F i.val) × AbelianBlock F where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun x i := if h : IsAbelian F i then x.2 ⟨i, h⟩ else x.1 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : IsAbelian F i <;> simp [h]
  right_inv x := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [i.property]
  map_mul' _ _ := rfl

/-- Subgroups after the split with surjective projections onto the nonabelian factors. -/
abbrev SplitFamily :=
  {H : Subgroup ((∀ i : NonabelianIndex F, F i.val) × AbelianBlock F) //
    ∀ i : NonabelianIndex F, Function.Surjective (fun h : H => h.val.1 i)}

/-- The split preserves every nonabelian projection condition. -/
def splitCode (H : SubdirectFamily F) : SplitFamily F := by
  refine ⟨H.val.map (factorSplit F).toMonoidHom, ?_⟩
  intro i y
  obtain ⟨x, hx⟩ := H.property i.val y
  exact ⟨⟨factorSplit F x.val, Subgroup.mem_map_of_mem _ x.property⟩, hx⟩

theorem splitCode_injective : Function.Injective (splitCode F) := by
  intro H K h
  apply Subtype.ext
  exact Subgroup.map_injective (f := (factorSplit F).toMonoidHom) (factorSplit F).injective
    (congrArg Subtype.val h)

theorem card_subdirect_le_split [∀ i, Finite (F i)] :
    Nat.card (SubdirectFamily F) ≤ Nat.card (SplitFamily F) :=
  Nat.card_le_card_of_injective (splitCode F) (splitCode_injective F)

/-- The part of the original physical degree carried by abelian quotient columns. -/
def abelianDegree (n : Fin t → ℕ) : ℕ := ∑ i : AbelianIndex F, n i.val

theorem abelianDegree_add_nonabelianDegree (n : Fin t → ℕ) :
    abelianDegree F n + (∑ i : NonabelianIndex F, n i.val) = ∑ i, n i :=
  Fintype.sum_subtype_add_sum_subtype (IsAbelian F) n

private theorem card_pi_le_pow_half_sum {I : Type} [Fintype I]
    (V : I → Type) [∀ i, Finite (V i)] (n : I → ℕ)
    (hcard : ∀ i, Nat.card (V i) ≤ 2 ^ (n i / 2)) :
    Nat.card (∀ i, V i) ≤ 2 ^ ((∑ i, n i) / 2) := by
  have hsum : (∑ i, n i / 2) ≤ (∑ i, n i) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i, 2 ^ (n i / 2) := Finset.prod_le_prod (fun i _ => hcard i)
    _ = 2 ^ (∑ i, n i / 2) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hsum

/-- A product of finitely many `2`-groups is a `2`-group. -/
theorem isPGroup_two_pi {I : Type*} [Finite I] (V : I → Type*) [∀ i, Group (V i)]
    (hV : ∀ i, IsPGroup 2 (V i)) : IsPGroup 2 (∀ i, V i) := by
  let : Fintype I := Fintype.ofFinite I
  intro g
  choose k hk using fun i => (hV i).exists_orderOf_dvd_pow (g i)
  refine ⟨Finset.univ.sup k, funext fun i => ?_⟩
  change (g i) ^ (2 ^ Finset.univ.sup k) = 1
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact (hk i).trans (pow_dvd_pow 2 (Finset.le_sup (f := k) (Finset.mem_univ i)))

/-- A commutative quotient of a `2`-subgroup of `S_n` has order at most `2^⌊n/2⌋`. -/
theorem card_le_two_pow_div_two_of_surjective {n : ℕ} (U : Subgroup (Equiv.Perm (Fin n)))
    (hU : IsPGroup 2 U) {A : Type*} [CommGroup A] (q : U →* A) (hq : Function.Surjective q) :
    Nat.card A ≤ 2 ^ (n / 2) := by
  simpa only [Nat.card_fin] using card_le_pow_of_isPGroup_of_surjective (Y := Fin n) hU q hq

variable [∀ i, Finite (F i)]

omit [∀ i, Finite (F i)] in
theorem abelianBlock_is_binary (hF : ∀ i, IsPGroup 2 (F i)) : IsPGroup 2 (AbelianBlock F) :=
  isPGroup_two_pi (AbelianFactor F) fun i => hF i.val

/-- The combined abelian block uses at most half its original physical degree in binary order. -/
theorem card_abelianBlock_le (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i)) :
    Nat.card (AbelianBlock F) ≤ 2 ^ (abelianDegree F n / 2) :=
  card_pi_le_pow_half_sum (AbelianFactor F) (fun i => n i.val) fun i =>
    card_le_two_pow_div_two_of_surjective (U i.val) (hU i.val) (q i.val) (hq i.val)

theorem card_abelianBlock_le_rpow (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i)) :
    (Nat.card (AbelianBlock F) : ℝ) ≤ (2 : ℝ) ^ ((abelianDegree F n : ℝ) / 2) := by
  calc
    _ ≤ (2 : ℝ) ^ (abelianDegree F n / 2 : ℕ) := by
      exact_mod_cast card_abelianBlock_le F n U hU q hq
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) Nat.cast_div_le

/-- When every column is abelian, the exact product order bound already gives
an upper bound on all subdirect subgroups. -/
theorem card_subdirect_all_abelian_nat (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i))
    (hF : ∀ i, IsAbelian F i) :
    Nat.card (SubdirectFamily F) ≤
      ((∑ i, n i) / 2 + 1) * 2 ^ (((∑ i, n i) / 2 + 1) ^ 2 / 4) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Nat.card (∀ i, F i) ≤ 2 ^ ((∑ i, n i) / 2) := by
    apply card_pi_le_pow_half_sum F n
    intro i
    let : CommGroup (F i) := { (inferInstance : Group (F i)) with mul_comm := hF i }
    exact card_le_two_pow_div_two_of_surjective (U i) (hU i) (q i) (hq i)
  have hP : IsPGroup 2 (∀ i, F i) :=
    isPGroup_two_pi F fun i => (hU i).of_surjective (q i) (hq i)
  have hsub : Nat.card (SubdirectFamily F) ≤ Nat.card (Subgroup (∀ i, F i)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact hsub.trans (card_subgroups_pGroup_le_of_card_le 2 _ hP hc)

theorem half_order_subgroup_budget_le (b : ℕ) :
    (((b / 2 + 1) * 2 ^ ((b / 2 + 1) ^ 2 / 4) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + (b : ℝ) + 1) := by
  let a : ℕ := b / 2
  let e : ℕ := (a + 1) ^ 2 / 4
  have ha : (a : ℝ) ≤ (b : ℝ) / 2 := Nat.cast_div_le
  have hNat : (a + 1) * 2 ^ e ≤ 2 ^ (a + e) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hquad : (e : ℝ) ≤ (b : ℝ) ^ 2 / 16 + (b : ℝ) / 4 + 1 / 4 := by
    have hs : ((a : ℝ) + 1) ^ 2 ≤ ((b : ℝ) / 2 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add ha (le_refl 1)) 2
    calc
      _ ≤ ((a : ℝ) + 1) ^ 2 / 4 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        change ((((a + 1) ^ 2 / 4 : ℕ) : ℝ) * 4) ≤ ((a : ℝ) + 1) ^ 2
        exact_mod_cast Nat.div_mul_le_self ((a + 1) ^ 2) 4
      _ ≤ (((b : ℝ) / 2 + 1) ^ 2) / 4 := div_le_div_of_nonneg_right hs (by norm_num)
      _ = _ := by ring
  change (((a + 1) * 2 ^ e : ℕ) : ℝ) ≤ _
  apply (show (((a + 1) * 2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ (a + e : ℕ) by
    exact_mod_cast hNat).trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [hquad, ha, Nat.cast_nonneg (α := ℝ) b]

/-- The all-abelian terminal word has the canonical quadratic exponent with coefficient one. -/
theorem card_subdirect_all_abelian (n : Fin t → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (q : ∀ i, U i →* F i) (hq : ∀ i, Function.Surjective (q i))
    (hF : ∀ i, IsAbelian F i) {b : ℕ} (hdeg : (∑ i, n i) = b) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) ^ 2 / 16 + (b : ℝ) * Real.logb 2 ((b : ℝ) + 2) + 4) := by
  have h := card_subdirect_all_abelian_nat F n U hU q hq hF
  rw [hdeg] at h
  have hc := (show (Nat.card (SubdirectFamily F) : ℝ) ≤ _ from by exact_mod_cast h).trans
    (half_order_subgroup_budget_le b)
  have hL : 1 ≤ Real.logb 2 ((b : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  apply hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have h := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) b)
  linarith

end Erdos1162.AbelianQuotientWord

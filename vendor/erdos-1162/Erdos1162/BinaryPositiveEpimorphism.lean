module

public import Erdos1162.TwoGroupSurjectionCount
public import Erdos1162.QuotientLogarithms
public import Mathlib.Data.Nat.Log
import Erdos1162.AbelianQuotientWord
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting surjections onto 2-groups with a reserve

Suppose `G` and `Q` are 2-groups of orders at most `2^B` and `2^k`, and `π` maps `G` onto a product
of groups of orders at most `2^k`. For a normal `F ≤ Q`, if normal subgroups of `G` inside
`[G,G] ⊓ ker π` need at most `d` normal generators, the surjection count is at most
`surjCountFactor k B * |C_Q(F)|^(rank G) * |[F,Q]|^d`. Under the width, rank and excess hypotheses
for budgets `b` and `w`, the last two factors fit within `2^(b²/16 - (b-w)²/16)`, also for product
subgroups.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators commutatorElement

namespace Erdos1162.BinaryPositiveEpimorphism

/-- The constant in the count of surjections onto a group of order at most `2 ^ k`,
with the product factors also of order at most `2 ^ k`. -/
def epiCountConstant (k : ℕ) : ℕ :=
  (2 ^ k) ^ k * (2 ^ k) ^ (((2 ^ k) ^ k * 2 ^ k) ^ 2 ^ k)

/-- The constant times the count of padded index tuples into a source of order at most `2 ^ B`. -/
def surjCountFactor (k B : ℕ) : ℝ := (epiCountConstant k : ℝ) * ((B : ℝ) + 1) ^ k

private theorem epiCountConstant_pos (k : ℕ) : 0 < epiCountConstant k := by
  unfold epiCountConstant
  positivity

theorem one_le_surjCountFactor (k B : ℕ) : 1 ≤ surjCountFactor k B := by
  have hU : (1 : ℝ) ≤ epiCountConstant k := by exact_mod_cast epiCountConstant_pos k
  have hB : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith [B.cast_nonneg (α := ℝ)])
  simpa only [surjCountFactor, one_mul] using mul_le_mul hU hB zero_le_one (by linarith)

/-- The exponent turning the factor into a power of `B + 2`. -/
def surjCountExponent (k : ℕ) : ℕ := Nat.log 2 (epiCountConstant k) + 1 + k

theorem surjCountFactor_le_rpow (k B : ℕ) :
    surjCountFactor k B ≤ ((B : ℝ) + 2) ^ (surjCountExponent k : ℝ) := by
  have hbase : (2 : ℝ) ≤ (B : ℝ) + 2 := by linarith [B.cast_nonneg (α := ℝ)]
  have hconst :
      (epiCountConstant k : ℝ) ≤ ((B : ℝ) + 2) ^ (Nat.log 2 (epiCountConstant k) + 1) := by
    have hlt := Nat.lt_pow_succ_log_self one_lt_two (epiCountConstant k)
    calc (epiCountConstant k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (epiCountConstant k) + 1) := by
          exact_mod_cast hlt.le
      _ ≤ _ := pow_le_pow_left₀ zero_le_two hbase _
  have hpow : ((B : ℝ) + 1) ^ k ≤ ((B : ℝ) + 2) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  rw [Real.rpow_natCast, surjCountExponent, pow_add, surjCountFactor]
  exact mul_le_mul hconst hpow (by positivity) (by positivity)

/-- A finite nonempty type's order to a natural power, written as a real power of two. -/
private theorem natCard_pow_eq_rpow_logb (V : Type*) [Finite V] [Nonempty V] (d : ℕ) :
    (Nat.card V : ℝ) ^ d = (2 : ℝ) ^ (Real.logb 2 (Nat.card V) * d) := by
  rw [Real.rpow_mul_natCast zero_le_two,
    Real.rpow_logb zero_lt_two one_lt_two.ne' (Nat.cast_pos.mpr Nat.card_pos)]

section Product

variable {G Q I : Type} [Group G] [Finite G] [Group Q] [Finite Q] [Fintype I]
  (P : I → Type) [∀ i, Group (P i)] [∀ i, Finite (P i)] (π : G →* ∀ i, P i)

/-- With all orders bounded by powers of two, the surjection count is bounded by the constant,
a power of `B + 1`, and the centralizer and commutator factors. -/
theorem card_surjective_le_uniform (hG : IsPGroup 2 G) (hQ : IsPGroup 2 Q)
    (hπ : Function.Surjective π) (F : Subgroup Q) [F.Normal] (k B d : ℕ)
    (hGcard : Nat.card G ≤ 2 ^ B) (hQcard : Nat.card Q ≤ 2 ^ k)
    (hPcard : ∀ i, Nat.card (P i) ≤ 2 ^ k)
    (hd : ∀ U : Subgroup G, U.Normal → U ≤ commutator G ⊓ π.ker → normalGenerationNumber U ≤ d) :
    Nat.card {f : G →* Q // Function.Surjective f} ≤
      epiCountConstant k * (B + 1) ^ k *
        (Nat.card (Subgroup.centralizer (F : Set Q))) ^ Group.rank G *
        (Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q)) ^ d := by
  let m : ℕ := 2 ^ k
  let ℓ := Nat.log 2 (Nat.card Q)
  let c := Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q)
  let z := Nat.card (Subgroup.centralizer (F : Set Q))
  let count (b q j γ a : ℕ) :=
    (b + 1) ^ j * q ^ j * c ^ d * q ^ ((m ^ j * γ) ^ a) * z ^ Group.rank G
  have hm : 1 ≤ m := Nat.succ_le_of_lt (pow_pos two_pos _)
  have hmono {b b' q q' j j' γ γ' a a' : ℕ}
      (hb : b ≤ b') (hq : q ≤ q') (hj : j ≤ j') (hγ : γ ≤ γ') (ha : a ≤ a')
      (hq' : 1 ≤ q') (hγ' : 1 ≤ γ') : count b q j γ a ≤ count b' q' j' γ' a' := by
    have hbase : 1 ≤ m ^ j' * γ' := Nat.mul_pos (pow_pos hm _) hγ'
    dsimp only [count]
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
    · exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul (pow_le_pow (Nat.add_le_add_right hb 1) (Nat.succ_pos _) hj)
          (pow_le_pow hq hq' hj))
    · exact pow_le_pow hq hq' (pow_le_pow
        (Nat.mul_le_mul (Nat.pow_le_pow_right hm hj) hγ) hbase ha)
  have hlogG : Nat.log 2 (Nat.card G) ≤ B :=
    (Nat.log_mono_right hGcard).trans_eq (Nat.log_pow (by decide +kernel) _)
  have hℓ : ℓ ≤ k :=
    (Nat.log_mono_right hQcard).trans_eq (Nat.log_pow (by decide +kernel) _)
  have hc : c ≤ m := (Subgroup.card_le_card_group _).trans hQcard
  have hF : Nat.card F ≤ m := (Subgroup.card_le_card_group F).trans hQcard
  calc
    _ ≤ count (Nat.log 2 (Nat.card G)) (Nat.card Q) ℓ c (Nat.card F) :=
      card_surjective_le_mul_card_centralizer_pow hG hQ π hπ F hm hPcard hd
    _ ≤ count B m k m m := hmono hlogG hQcard hℓ hc hF hm hm
    _ = _ := by
      unfold epiCountConstant
      dsimp [count, m, c, z]
      ac_rfl

/-- The uniform count in the form of a reserve: the centralizer and commutator factors fit
into the gain of `b ^ 2 / 16` over `(b - w) ^ 2 / 16`. -/
theorem card_surjective_le_reserve (hG : IsPGroup 2 G) (hQ : IsPGroup 2 Q)
    (hπ : Function.Surjective π) (F : Subgroup Q) [F.Normal] (k B d : ℕ)
    (hGcard : Nat.card G ≤ 2 ^ B) (hQcard : Nat.card Q ≤ 2 ^ k)
    (hPcard : ∀ i, Nat.card (P i) ≤ 2 ^ k)
    (hd : ∀ U : Subgroup G, U.Normal → U ≤ commutator G ⊓ π.ker → normalGenerationNumber U ≤ d)
    {e b w b₃ b₄ : ℝ} (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄) (hwidth : b₃ + b₄ = b - w)
    (hexcess : e * centralizerLog F + commutatorLog F ≤ w / 2)
    (hzcap : centralizerLog F ≤ w / 4)
    (hsource : (Group.rank G : ℝ) ≤ e * b₃ / 4 + b₄ / 2) (hnormal : (d : ℝ) ≤ b₃ / 4) :
    (Nat.card {f : G →* Q // Function.Surjective f} : ℝ) ≤
      surjCountFactor k B * (2 : ℝ) ^ (b ^ 2 / 16 - (b - w) ^ 2 / 16) := by
  have hcount := card_surjective_le_uniform P π hG hQ hπ F k B d hGcard hQcard hPcard hd
  set z := centralizerLog F
  set γ := commutatorLog F
  set r := Group.rank G
  have hz : 0 ≤ z := centralizerLog_nonneg F
  have hγ : 0 ≤ γ := commutatorLog_nonneg F
  have hgain : z * r + γ * d ≤ b ^ 2 / 16 - (b - w) ^ 2 / 16 := by
    have h₁ := mul_le_mul_of_nonneg_left hsource hz
    have h₂ := mul_le_mul_of_nonneg_left hnormal hγ
    have h₃ := mul_le_mul_of_nonneg_left hexcess hb₃
    have h₄ := mul_le_mul_of_nonneg_left hzcap hb₄
    have hb : b = b₃ + b₄ + w := by linarith
    subst hb
    nlinarith [sq_nonneg w]
  have hfactor : 0 ≤ surjCountFactor k B := zero_le_one.trans (one_le_surjCountFactor k B)
  calc (Nat.card {f : G →* Q // Function.Surjective f} : ℝ)
      ≤ surjCountFactor k B * ((Nat.card (Subgroup.centralizer (F : Set Q)) : ℝ) ^ r *
          (Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q) : ℝ) ^ d) := by
        rw [surjCountFactor, ← mul_assoc]
        exact_mod_cast hcount
    _ = surjCountFactor k B * (2 : ℝ) ^ (z * r + γ * d) := by
        rw [natCard_pow_eq_rpow_logb, natCard_pow_eq_rpow_logb, ← Real.rpow_add zero_lt_two]
        rfl
    _ ≤ surjCountFactor k B * (2 : ℝ) ^ (b ^ 2 / 16 - (b - w) ^ 2 / 16) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hgain) hfactor

end Product

section LiteralWord

variable {I : Type} [Fintype I] (V : I → Type) [∀ i, Group (V i)] [∀ i, Finite (V i)]

/-- Restrict a subgroup of the product to the coordinates in `T`. -/
def finsetRestrictHom (A : Subgroup (∀ i, V i)) (T : Finset I) : A →* ∀ i : T, V i.val where
  toFun x j := (x : ∀ i, V i) j.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The reserve bound for a subgroup `A` of a product of `2`-groups, restricted onto the
coordinates in `T`. -/
theorem card_surjective_subgroup_le_reserve (n : I → ℕ) (hV : ∀ i, IsPGroup 2 (V i))
    (horder : ∀ i, Nat.card (V i) ≤ 2 ^ n i)
    (A : Subgroup (∀ i, V i)) (T : Finset I) (hT : Function.Surjective (finsetRestrictHom V A T))
    {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q) (F : Subgroup Q) [F.Normal]
    (k B d : ℕ) (hB : (∑ i, n i) ≤ B) (hcut : ∀ i, n i ≤ k) (hQcard : Nat.card Q ≤ 2 ^ k)
    (hd : ∀ U : Subgroup A, U.Normal →
      U ≤ commutator A ⊓ (finsetRestrictHom V A T).ker → normalGenerationNumber U ≤ d)
    {e w b₃ b₄ : ℝ} (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄)
    (hwidth : b₃ + b₄ = ∑ i, (n i : ℝ))
    (hexcess : e * centralizerLog F + commutatorLog F ≤ w / 2)
    (hzcap : centralizerLog F ≤ w / 4)
    (hsource : (Group.rank A : ℝ) ≤ e * b₃ / 4 + b₄ / 2) (hnormal : (d : ℝ) ≤ b₃ / 4) :
    (Nat.card {f : A →* Q // Function.Surjective f} : ℝ) ≤
      surjCountFactor k B *
        (2 : ℝ) ^ (((∑ i, (n i : ℝ)) + w) ^ 2 / 16 - (∑ i, (n i : ℝ)) ^ 2 / 16) := by
  have hA : IsPGroup 2 A := (AbelianQuotientWord.isPGroup_two_pi V hV).to_subgroup A
  have hAcard : Nat.card A ≤ 2 ^ B :=
    calc Nat.card A ≤ Nat.card (∀ i, V i) := Subgroup.card_le_card_group A
      _ = ∏ i, Nat.card (V i) := Nat.card_pi
      _ ≤ ∏ i, 2 ^ n i := Finset.prod_le_prod fun i _ => horder i
      _ = 2 ^ ∑ i, n i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ B := Nat.pow_le_pow_right two_pos hB
  have hpieces (i : T) : Nat.card (V i.1) ≤ 2 ^ k :=
    (horder i.1).trans (Nat.pow_le_pow_right two_pos (hcut i.1))
  have hbound := card_surjective_le_reserve (fun i : T => V i.1) (finsetRestrictHom V A T) hA hQ
    hT F k B d hAcard hQcard hpieces hd (b := (∑ i, (n i : ℝ)) + w) hb₃ hb₄
    (by rw [hwidth, add_sub_cancel_right]) hexcess hzcap hsource hnormal
  rwa [add_sub_cancel_right] at hbound

end LiteralWord
end Erdos1162.BinaryPositiveEpimorphism

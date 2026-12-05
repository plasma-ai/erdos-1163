module

public import Erdos1162.JointPrimeQuotientComparison
public import Erdos1162.PrimeCharacterBound
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-character budget for the affine group of degree thirty-two

Defines `affineThirtyTwoOrder = 2^15 · 3² · 5 · 7 · 31` and shows that `a³ ≤ 3^b` implies
`a ≤ 2^((17/32)b)` for natural `a,b`. For `d ≥ 1` and `J ≤ S_b`,
`exists_affineThirtyTwo_character_budget` chooses bounds `M p` for the numbers of characters to
`ZMod p` from subgroups of index at most `d` in `J`. For every natural `r` and divisor `n` of
`affineThirtyTwoOrder`, the product of `(M p)^r` over the prime factors of `n` with multiplicity is
at most `312480^(d r) 2^((245/32)r b)`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

local instance finiteAffineCharacterMonoidHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

/-- The order of the binary affine group on thirty-two points. -/
def affineThirtyTwoOrder : ℕ := 2^15 * 3^2 * 5 * 7 * 31

private def affineThirtyTwoPrimeFactors : List ℕ := List.replicate 15 2 ++ [3,3,5,7,31]

private theorem affineThirtyTwoPrimeFactors_perm :
    List.Perm affineThirtyTwoPrimeFactors affineThirtyTwoOrder.primeFactorsList := by
  apply Nat.primeFactorsList_unique
  · norm_num [affineThirtyTwoPrimeFactors,affineThirtyTwoOrder,List.prod_append,List.prod_replicate]
  · intro p hp
    simp only [affineThirtyTwoPrimeFactors,List.mem_append,List.mem_replicate,List.mem_cons,
      List.not_mem_nil,or_false] at hp
    rcases hp with ⟨_,rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A cube bound `a^3 ≤ 3^b` gives `a ≤ 2^((17/32) b)`, because `3^32 ≤ 2^51`. -/
theorem natCast_le_two_rpow_seventeen_thirty_seconds_mul_of_pow_three_le {a b : ℕ}
    (h : a^3 ≤ 3^b) : (a : ℝ) ≤ (2 : ℝ)^((17/32 : ℝ)*b) := by
  have hnat : a^96 ≤ 2^(51*b) :=
    calc
      a^96 = (a^3)^32 := by rw [← pow_mul]
      _ ≤ (3^b)^32 := Nat.pow_le_pow_left h 32
      _ = (3^32)^b := by rw [← pow_mul,mul_comm,pow_mul]
      _ ≤ (2^51)^b := Nat.pow_le_pow_left (by norm_num) b
      _ = 2^(51*b) := by rw [pow_mul]
  have hpow : ((2 : ℝ)^((17/32 : ℝ)*b))^96 = (2 : ℝ)^(51*b) := by
    rw [← Real.rpow_natCast _ 96,← Real.rpow_mul (by norm_num),← Real.rpow_natCast _ (51*b)]
    congr 1
    push_cast
    ring
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) (by positivity) (by norm_num : 96 ≠ 0)).mp ?_
  rw [hpow]
  exact_mod_cast hnat

/-- Five odd-prime factors share five of the fifteen binary character
factors. All maxima use the same exterior and the same index bound. -/
theorem exists_affineThirtyTwo_character_budget {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ M : ℕ → ℕ, (∀ p, 1 ≤ M p) ∧
      (∀ p (F : Subgroup (Perm (Fin b))), F ≤ J → F.relIndex J ≤ d →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M p) ∧
      ∀ (r n : ℕ), n ∣ affineThirtyTwoOrder →
        (((n.primeFactorsList.map (fun p => M p ^ r)).prod : ℕ):ℝ) ≤
          ((312480:ℝ)^d)^r*(2:ℝ)^((245/32:ℝ)*r*b) := by
  classical
  let P := {F : Subgroup (Perm (Fin b)) // F ≤ J ∧ F.relIndex J ≤ d}
  let : Fintype P := Fintype.ofFinite _
  let chars (p : ℕ) (F : Subgroup (Perm (Fin b))) := Nat.card (F →* Multiplicative (ZMod p))
  let M (p : ℕ) := max 1 (Finset.univ.sup (fun F : P => chars p F.val))
  have hM (p : ℕ) : 1 ≤ M p := le_max_left ..
  have hc (p : ℕ) (F : Subgroup (Perm (Fin b))) (hF : F ≤ J) (hi : F.relIndex J ≤ d) :
      chars p F ≤ M p :=
    (Finset.le_sup (f := fun F : P => chars p F.val) (Finset.mem_univ ⟨F,hF,hi⟩)).trans (le_max_right ..)
  have hupper (p K : ℕ) (hK : 1 ≤ K) (hu : ∀ F : P, chars p F.val ≤ K) : M p ≤ K :=
    max_le hK (Finset.sup_le (fun F _ => hu F))
  let E : ℝ := (2:ℝ)^((17/32:ℝ)*b)
  let T : ℝ := (2:ℝ)^((1/2:ℝ)*b)
  have h2 : (M 2:ℝ) ≤ T := by
    have hu : M 2 ≤ 2^(b/2) := hupper 2 _ (Nat.one_le_pow _ _ (by decide))
      (fun F => permutation_prime_character_card_le Nat.prime_two F.val)
    apply (show (M 2:ℝ) ≤ (2:ℝ)^(b/2:ℕ) by exact_mod_cast hu).trans
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (2:ℝ)*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.mul_div_le b 2
    linarith
  have hpair (p : ℕ) (hp : 0 < p) (hcop : Nat.Coprime 2 p) :
      (M 2:ℝ)*(M p:ℝ) ≤ ((2:ℝ)*p)^d*E := by
    obtain ⟨A,B,X,Y,hall,hA,hB,hjoint⟩ :=
      exists_bounded_index_coprime_character_budget (by decide : 0 < 2) hp hcop J d hd
    let : NeZero p := ⟨hp.ne'⟩
    let F₀ : P := ⟨J,le_rfl,by simpa using hd⟩
    have hF₀ := hall F₀.val F₀.property.1 F₀.property.2
    have hApos : 1 ≤ A := (show 1 ≤ chars 2 F₀.val from Nat.card_pos).trans hF₀.1
    have hBpos : 1 ≤ B := (show 1 ≤ chars p F₀.val from Nat.card_pos).trans hF₀.2
    have hM2 := hupper 2 A hApos (fun F => (hall F.val F.property.1 F.property.2).1)
    have hMp := hupper p B hBpos (fun F => (hall F.val F.property.1 F.property.2).2)
    have hnat : M 2 * M p ≤ (2*p)^d*(X*Y) := by
      apply (Nat.mul_le_mul (hM2.trans hA) (hMp.trans hB)).trans_eq
      rw [mul_pow]
      ring
    have hreal : (M 2:ℝ)*(M p:ℝ) ≤ ((2:ℝ)*p)^d*((X*Y:ℕ):ℝ) := by exact_mod_cast hnat
    exact hreal.trans (mul_le_mul_of_nonneg_left
      (natCast_le_two_rpow_seventeen_thirty_seconds_mul_of_pow_three_le hjoint) (by positivity))
  have h3 := hpair 3 (by decide) (by decide)
  have h5 := hpair 5 (by decide) (by decide)
  have h7 := hpair 7 (by decide) (by decide)
  have h31 := hpair 31 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*3 = 6 by norm_num,
    show (2:ℝ)*5 = 10 by norm_num,show (2:ℝ)*7 = 14 by norm_num,
    show (2:ℝ)*31 = 62 by norm_num] at h3 h5 h7 h31
  have hprod : ((affineThirtyTwoPrimeFactors.map M).prod:ℝ) =
      (M 2:ℝ)^10*((M 2:ℝ)*M 3)^2*((M 2:ℝ)*M 5)*((M 2:ℝ)*M 7)*((M 2:ℝ)*M 31) := by
    simp only [affineThirtyTwoPrimeFactors,List.map_append,List.prod_append,List.map_replicate,
      List.prod_replicate,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_one]
    ring
  have hconst : ((6:ℝ)^d)^2*(10:ℝ)^d*(14:ℝ)^d*(62:ℝ)^d = (312480:ℝ)^d := by
    rw [← pow_mul,mul_comm d 2,pow_mul,← mul_pow,← mul_pow,← mul_pow]
    norm_num
  have hexp : T^10*E^5 = (2:ℝ)^((245/32:ℝ)*b) := by
    dsimp only [T,E]
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hone : ((affineThirtyTwoPrimeFactors.map M).prod:ℝ) ≤
      (312480:ℝ)^d*(2:ℝ)^((245/32:ℝ)*b) := by
    rw [hprod]
    calc
      _ ≤ T^10*((6:ℝ)^d*E)^2*((10:ℝ)^d*E)*((14:ℝ)^d*E)*((62:ℝ)^d*E) := by gcongr
      _ = (((6:ℝ)^d)^2*(10:ℝ)^d*(14:ℝ)^d*(62:ℝ)^d)*(T^10*E^5) := by ring
      _ = _ := by rw [hconst,hexp]
  refine ⟨M,hM,hc,?_⟩
  intro r n hn
  obtain ⟨c,hc'⟩ := hn
  have hnc : n*c ≠ 0 := hc' ▸ (by decide : affineThirtyTwoOrder ≠ 0)
  have hfac := affineThirtyTwoPrimeFactors_perm.trans
    (hc' ▸ Nat.perm_primeFactorsList_mul (left_ne_zero_of_mul hnc) (right_ne_zero_of_mul hnc))
  have hpad : (n.primeFactorsList.map (fun p => M p ^ r)).prod ≤
      (affineThirtyTwoPrimeFactors.map (fun p => M p ^ r)).prod := by
    rw [(hfac.map _).prod_eq,List.map_append,List.prod_append]
    apply Nat.le_mul_of_pos_right
    apply List.prod_pos
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_pos (hM p)
  have hpow : (affineThirtyTwoPrimeFactors.map (fun p => M p ^ r)).prod =
      ((affineThirtyTwoPrimeFactors.map M).prod)^r := by
    simpa only [List.map_map,Function.comp_def,powMonoidHom_apply] using
      ((powMonoidHom (α := ℕ) r).map_list_prod (affineThirtyTwoPrimeFactors.map M)).symm
  rw [hpow] at hpad
  calc
    _ ≤ ((affineThirtyTwoPrimeFactors.map M).prod:ℝ)^r := by exact_mod_cast hpad
    _ ≤ ((312480:ℝ)^d*(2:ℝ)^((245/32:ℝ)*b))^r := pow_le_pow_left₀ (by positivity) hone r
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast (by norm_num),
        show ((245/32:ℝ)*b)*r = (245/32:ℝ)*r*b by ring]

/-- info: 'Erdos1162.exists_affineThirtyTwo_character_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_affineThirtyTwo_character_budget

end Erdos1162

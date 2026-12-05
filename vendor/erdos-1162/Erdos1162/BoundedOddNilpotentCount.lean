module

public import Erdos1162.NilpotentOrbitFamilies
public import Erdos1162.OddSubdirectFamily
public import Erdos1162.BoundedOrbitWords
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Group.End
import Mathlib.Tactic

/-!
# Count of bounded odd nilpotent permutation groups

`OddSubdirectCountBound` is the local count: subdirect subgroups of a product of `t` transitive
nilpotent groups of odd order, each of order at most `2^B`, and total degree `b` number at most a
combinatorial factor times `2^((log₂ 3 / 27) b² + t B²)`. Under it, `card_le` gives
`|BoundedOddNilpotentFamily C b| ≤ 2^(b²/16 + c b log₂(b + 2))` with `c = 2^(C!) + 3 + C! + (C!)²`,
by recording each group through its orbit word; the odd exponent fits since `log₂ 3 / 27 ≤ 1/16`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

/-- The local count on any fixed list of odd nilpotent transitive factors. -/
def OddSubdirectCountBound : Prop :=
  ∀ {t : ℕ} (X : Fin t → Type) [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (U : ∀ i, Subgroup (Perm (X i))) [∀ i, IsPretransitive (U i) (X i)]
    [∀ i, Group.IsNilpotent (U i)],
    (∀ i, ¬ 2 ∣ Nat.card (U i)) →
    ∀ (B : ℝ) (K : ℕ), (∀ i, Real.logb 2 (Nat.card (U i)) ≤ B) →
    (∀ i, Nat.card (U i) ≤ K) →
      (Nat.card (OddSubdirectFamily (fun i => U i)) : ℝ) ≤
        (t.factorial * (t+1)^((2^K)*t) : ℕ) *
          (2:ℝ)^((Real.logb 2 3/27)*(∑ i : Fin t, (Nat.card (X i) : ℝ))^2+(t:ℝ)*B^2)

namespace BoundedOddNilpotentCount

open BoundedOrbitWords

private abbrev OddLetter (Y : Type) (U : Subgroup (Perm Y)) :=
  Group.IsNilpotent U ∧ ¬ 2 ∣ Nat.card U

private abbrev Skeleton (C b : ℕ) := Word OddLetter C b

private abbrev Target (C b : ℕ) :=
  Σ q : Skeleton C b, OddSubdirectFamily (fun i => ↥(q.2.val i))

private theorem oddLetter_actual {C b : ℕ} (G : BoundedOddNilpotentFamily C b)
    (i : Fin (Nat.card (orbitRel.Quotient G.val (Fin b)))) :
    OddLetter (Fiber (actualMap G.val) i) (restrict G.val i).range := by
  let : Group.IsNilpotent G.val := G.property.1
  let p := restrict G.val i
  exact ⟨Group.nilpotent_of_surjective p.rangeRestrict p.rangeRestrict_surjective,
    fun hd => G.property.2.1 (hd.trans (Subgroup.card_range_dvd p))⟩

private noncomputable def actualSkeleton {C b : ℕ} (G : BoundedOddNilpotentFamily C b) :
    Skeleton C b := actualWord G.val G.property.2.2 (oddLetter_actual G)

private noncomputable def actualTarget {C b : ℕ} (G : BoundedOddNilpotentFamily C b) :
    Target C b := by
  let : Group.IsNilpotent G.val := G.property.1
  refine ⟨actualSkeleton G,⟨(actualProduct G.val).range,actualProduct_range_subdirect G.val,
    Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective (actualProduct_injective G.val))⟩⟩

private noncomputable def recover {C b : ℕ} (s : Target C b) : Subgroup (Perm (Fin b)) :=
  s.2.val.map (realize s.1)

private theorem card_le_target (C b : ℕ) : Nat.card (BoundedOddNilpotentFamily C b) ≤
    Nat.card (Target C b) := by
  apply Nat.card_le_card_of_injective actualTarget
  intro G H he
  have hg : recover (actualTarget G) = G.val :=
    recover_actual G.val G.property.2.2 (oddLetter_actual G)
  have hh : recover (actualTarget H) = H.val :=
    recover_actual H.val H.property.2.2 (oddLetter_actual H)
  exact Subtype.ext (hg.symm.trans ((congrArg recover he).trans hh))

private theorem oddCoefficient_le : Real.logb 2 3/27 ≤ (1/16 : ℝ) := by
  have h := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 3^16) (by norm_num : (3:ℝ)^16 < 2^27)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

private theorem fixedSkeleton_card_le (h : OddSubdirectCountBound) {C b : ℕ} (q : Skeleton C b) :
    (Nat.card (OddSubdirectFamily (fun i => ↥(q.2.val i))) : ℝ) ≤
      ((b+1)^((2^C.factorial+1)*b) : ℕ)*
        (2:ℝ)^((b:ℝ)^2/16+(b:ℝ)*(C.factorial:ℝ)^2) := by
  let t := q.1.val.1.val
  let Y : Fin t → Type := Fiber q.1.val
  let U : ∀ i, Subgroup (Perm (Y i)) := q.2.val
  let K := C.factorial
  let (i : Fin t) : Nonempty (Y i) := (q.1.property i).1
  let (i : Fin t) : IsPretransitive (U i) (Y i) := (q.2.property i).1
  let (i : Fin t) : Group.IsNilpotent (U i) := (q.2.property i).2.1
  have hodd (i : Fin t) : ¬ 2 ∣ Nat.card (U i) := (q.2.property i).2.2
  have hK (i : Fin t) : Nat.card (U i) ≤ K := by
    calc
      _ ≤ Nat.card (Perm (Y i)) := (U i).card_le_card_group
      _ = (Nat.card (Y i)).factorial := Nat.card_perm
      _ ≤ K := Nat.factorial_le (q.1.property i).2.le
  have hB (i : Fin t) : Real.logb 2 (Nat.card (U i)) ≤ (K:ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast (Nat.card_pos (α := ↥(U i))))).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (hK i).trans (Nat.lt_two_pow_self (n := K)).le
  have hsum : (∑ i : Fin t, (Nat.card (Y i) : ℝ)) = b := by
    have hn : (∑ i : Fin t, Nat.card (Y i)) = b := sum_card_fibre q.1
    exact_mod_cast hn
  have htb : t ≤ b := Nat.le_of_lt_succ q.1.val.1.isLt
  have hh := h Y U hodd (K:ℝ) K hB hK
  rw [hsum] at hh
  have hpoly : t.factorial*(t+1)^((2^K)*t) ≤ (b+1)^((2^K+1)*b) := by
    have hf : t.factorial ≤ (b+1)^b :=
      (Nat.factorial_le htb).trans ((Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left (by omega) _))
    have hp : (t+1)^((2^K)*t) ≤ (b+1)^((2^K)*b) :=
      (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ htb))
    exact (Nat.mul_le_mul hf hp).trans_eq (by rw [← pow_add,Nat.add_mul,one_mul,Nat.add_comm b (2^K*b)])
  apply hh.trans
  apply mul_le_mul (by exact_mod_cast hpoly) _ (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right oddCoefficient_le (sq_nonneg (b:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ b by exact_mod_cast htb) (sq_nonneg (K:ℝ))
  change Real.logb 2 3/27*(b:ℝ)^2+(t:ℝ)*(K:ℝ)^2 ≤ (b:ℝ)^2/16+(b:ℝ)*(K:ℝ)^2
  linarith only [h₁,h₂]

private theorem target_card_le (h : OddSubdirectCountBound) (C b : ℕ) :
    (Nat.card (Target C b) : ℝ) ≤
      ((b+1)^((2^C.factorial+3)*b) : ℕ)*((2^C.factorial)^b : ℕ)*
        (2:ℝ)^((b:ℝ)^2/16+(b:ℝ)*(C.factorial:ℝ)^2) := by
  classical
  let : Fintype (Skeleton C b) := Fintype.ofFinite _
  let P := ((b+1)^((2^C.factorial+1)*b) : ℕ) *
    (2:ℝ)^((b:ℝ)^2/16+(b:ℝ)*(C.factorial:ℝ)^2)
  rw [Nat.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _q : Skeleton C b, P := Finset.sum_le_sum (fun q _ => fixedSkeleton_card_le h q)
    _ = (Nat.card (Skeleton C b):ℝ)*P := by simp [Nat.card_eq_fintype_card]
    _ ≤ (((b+1)^(2*b)*(2^C.factorial)^b : ℕ):ℝ)*P :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast word_card_le OddLetter C b) (by positivity)
    _ = (((b+1)^(2*b)*(b+1)^((2^C.factorial+1)*b) : ℕ):ℝ)*
        ((2^C.factorial)^b : ℕ)*(2:ℝ)^((b:ℝ)^2/16+(b:ℝ)*(C.factorial:ℝ)^2) := by
      dsimp only [P]
      push_cast
      ring
    _ = _ := by
      have he : 2*b+(2^C.factorial+1)*b = (2^C.factorial+3)*b := by ring
      rw [← pow_add,he]

/-- Restore the original point labels and count all bounded odd nilpotent groups. -/
theorem card_le (h : OddSubdirectCountBound) (C b : ℕ) :
    (Nat.card (BoundedOddNilpotentFamily C b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16+((2^C.factorial+3+C.factorial+C.factorial^2 : ℕ):ℝ)*
        b*Real.logb 2 ((b:ℝ)+2)) := by
  let K := C.factorial
  let L := Real.logb 2 ((b:ℝ)+2)
  let m := (2^K+3)*b
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity),Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hm : (((b+1)^m : ℕ):ℝ) ≤ (2:ℝ)^((m:ℝ)*L) := by
    rw [mul_comm (m:ℝ),Real.rpow_mul (by norm_num),Real.rpow_natCast]
    rw [show (2:ℝ)^L = (b:ℝ)+2 from
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact_mod_cast Nat.pow_le_pow_left (show b+1 ≤ b+2 by omega) m
  have hbase : (((2^K)^b : ℕ):ℝ) = (2:ℝ)^((K:ℝ)*b) := by
    rw [← pow_mul,← Nat.cast_mul,Real.rpow_natCast]
    norm_cast
  apply (show (Nat.card (BoundedOddNilpotentFamily C b):ℝ) ≤ Nat.card (Target C b)
    by exact_mod_cast card_le_target C b).trans
  apply (target_card_le h C b).trans
  rw [hbase]
  have hcost : (m:ℝ)*L+(K:ℝ)*b+((b:ℝ)^2/16+(b:ℝ)*(K:ℝ)^2) ≤
      (b:ℝ)^2/16+((2^K+3+K+K^2 : ℕ):ℝ)*b*L := by
    have hscale := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ ((K:ℝ)+(K:ℝ)^2)*(b:ℝ) by positivity)
    dsimp [m]
    push_cast
    nlinarith only [hscale]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
      (by positivity)).trans
  rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost

end BoundedOddNilpotentCount
end Erdos1162

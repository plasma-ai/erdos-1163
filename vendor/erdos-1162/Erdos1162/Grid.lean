module

public import Erdos1162.ProductOfChains
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Digit sums and rank numbers of the grid

The grid `Grid p n` consists of words of length `n` on `Fin p`, ordered digitwise and ranked by
`Grid.digitSum`. Splitting off the leading digit gives `Grid.consOrderIso`, and for `p ≥ 1` a
symmetric chain decomposition gives symmetric rank numbers that increase weakly up to rank
`n * (p - 1) / 2` (`Grid.hasSymmetricChainDecomposition`). For binary words, the number with digit
sum `t` is `n.choose t` (`Grid.card_filter_digitSum_eq_choose`).
-/

@[expose] public section

/-!
# The grid `[p]^n`

The grid `[p]^n` is the set of words of length `n` whose digits lie in `[p] = {0, …, p - 1}`.
A word is the function from positions `Fin n` to digits `Fin p`, with the leading digit at
position `0`, so the digit tuple of a word is the word itself. The grid carries the digitwise
order, which is the pointwise order of functions, and the digit sum as its rank, with top rank
`n * (p - 1)`.

A word of length `n + 1` is its leading digit followed by its tail (`Grid.consOrderIso`). For
`p ≥ 1` the grid is the product of `n` chains of length `p`, so it has a symmetric chain
decomposition, and its rank numbers vanish above `n * (p - 1)`, are symmetric, increase up to
the middle, and are largest at the middle level. The binary words of length `n` with digit sum
`t` number `n.choose t`.
-/

namespace Erdos1162

open Finset

/-- The grid `[p]^n` of words of length `n` with digits in `[p] = {0, …, p - 1}`: the functions
from positions to digits, with the leading digit at position `0` and the digitwise order. -/
abbrev Grid (p n : ℕ) : Type := Fin n → Fin p

namespace Grid

variable {p n : ℕ}

/-- The digit sum of a word, the rank of the grid. -/
def digitSum (w : Grid p n) : ℕ := ∑ i, (w i : ℕ)

/-- The digit sum of a word is the sum of its digits. -/
theorem digitSum_def (w : Grid p n) : digitSum w = ∑ i, (w i : ℕ) := rfl

/-! ### Size and digit tuples -/

/-- The grid `[p]^n` has `p ^ n` points. -/
theorem card (p n : ℕ) : Fintype.card (Grid p n) = p ^ n := by
  simp

/-- The digitwise order: `u ≤ v` exactly when each digit of `u` is at most that of `v`. -/
theorem le_iff {u v : Grid p n} : u ≤ v ↔ ∀ i, u i ≤ v i :=
  Iff.rfl

/-- Every word has digit sum at most the top rank `n * (p - 1)`. -/
theorem digitSum_le (w : Grid p n) : digitSum w ≤ n * (p - 1) := by
  calc
    digitSum w ≤ ∑ _i : Fin n, (p - 1) := sum_le_sum fun i _ => by
      have := (w i).isLt
      omega
    _ = n * (p - 1) := by simp

/-- The single word of length `0`, the empty word, has digit sum `0`. -/
@[simp]
theorem digitSum_nil (w : Grid p 0) : digitSum w = 0 := by
  simp [digitSum_def]

/-! ### Splitting off the leading digit -/

/-- The order isomorphism `[p] × [p]^n ≃o [p]^(n+1)` sending `(a, u)` to the word `Fin.cons a u`
with leading digit `a` and tail `u`. Its inverse splits a word `w` into its leading digit `w 0`
and its tail `Fin.tail w`. -/
def consOrderIso (p n : ℕ) : Fin p × Grid p n ≃o Grid p (n + 1) :=
  Fin.consOrderIso fun _ => Fin p

/-- `consOrderIso` sends `(a, u)` to the word `Fin.cons a u`. -/
@[simp]
theorem consOrderIso_apply (a : Fin p) (u : Grid p n) :
    consOrderIso p n (a, u) = Fin.cons a u :=
  rfl

/-- The inverse of `consOrderIso` sends a word `w` to its leading digit `w 0` and its tail
`Fin.tail w`. -/
@[simp]
theorem consOrderIso_symm_apply (w : Grid p (n + 1)) :
    (consOrderIso p n).symm w = (w 0, Fin.tail w) :=
  rfl

/-- The word with leading digit `a` and tail `u` is at most the word with leading digit `b` and
tail `v` exactly when `a ≤ b` and `u ≤ v`. -/
theorem cons_le_cons {a b : Fin p} {u v : Grid p n} :
    (Fin.cons a u : Grid p (n + 1)) ≤ Fin.cons b v ↔ a ≤ b ∧ u ≤ v :=
  Fin.cons_le_cons

/-- The word with leading digit `a` and tail `u` has digit sum `a + digitSum u`. -/
@[simp]
theorem digitSum_cons (a : Fin p) (u : Grid p n) :
    digitSum (Fin.cons a u : Grid p (n + 1)) = a + digitSum u := by
  simp [digitSum_def, Fin.sum_univ_succ]

/-- A word of length `n + 1` has digit sum its leading digit plus the digit sum of its tail. -/
theorem digitSum_eq_add_digitSum_tail (w : Grid p (n + 1)) :
    digitSum w = w 0 + digitSum (Fin.tail w) := by
  rw [← digitSum_cons, Fin.cons_self_tail]

/-! ### Symmetric chain decomposition and rank numbers -/

/-- For `p ≥ 1` the grid `[p]^n` has a symmetric chain decomposition with top rank
`n * (p - 1)`. -/
theorem hasSymmetricChainDecomposition (hp : 1 ≤ p) (n : ℕ) :
    HasSymmetricChainDecomposition (digitSum : Grid p n → ℕ) (n * (p - 1)) := by
  have h := hasSymmetricChainDecomposition_pi_fin (fun _ : Fin n => p) fun _ => hp
  rwa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h

/-- No word of `[p]^n` has digit sum above the top rank `n * (p - 1)`. -/
theorem card_filter_digitSum_eq_zero {t : ℕ} (ht : n * (p - 1) < t) :
    #{w : Grid p n | digitSum w = t} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w _ hw
  have := digitSum_le w
  omega

/-- For `p ≥ 1`, the digit sums `n * (p - 1) - t` and `t` are taken by equally many words. -/
theorem card_filter_digitSum_sub (hp : 1 ≤ p) {t : ℕ} (ht : t ≤ n * (p - 1)) :
    #{w : Grid p n | digitSum w = n * (p - 1) - t} = #{w : Grid p n | digitSum w = t} :=
  (hasSymmetricChainDecomposition hp n).card_filter_rank_sub ht

/-- For `p ≥ 1`, the digit sum `s` is taken by at most as many words as the digit sum `t` when
`s ≤ t ≤ n * (p - 1) / 2`. -/
theorem card_filter_digitSum_mono (hp : 1 ≤ p) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ n * (p - 1) / 2) :
    #{w : Grid p n | digitSum w = s} ≤ #{w : Grid p n | digitSum w = t} :=
  (hasSymmetricChainDecomposition hp n).card_filter_rank_mono hst ht

/-- For `p ≥ 1`, no digit sum is taken by more words than the middle one,
`n * (p - 1) / 2`. -/
theorem card_filter_digitSum_le_half (hp : 1 ≤ p) (t : ℕ) :
    #{w : Grid p n | digitSum w = t} ≤ #{w : Grid p n | digitSum w = n * (p - 1) / 2} :=
  (hasSymmetricChainDecomposition hp n).card_filter_rank_le_half t

/-! ### The Boolean cube -/

/-- A binary digit is `1` if it equals `1` and `0` otherwise. -/
private theorem ite_eq_one_fin_two : ∀ d : Fin 2, (if d = 1 then 1 else 0) = d := by
  decide +kernel

/-- The digit sum of a binary word is the number of its digits equal to `1`. -/
theorem digitSum_eq_card_filter (w : Grid 2 n) : digitSum w = #{i | w i = 1} := by
  rw [digitSum_def, card_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [← congrArg Fin.val (ite_eq_one_fin_two (w i))]
  split <;> rfl

/-- The number of binary words of length `n` with digit sum `t` is `n.choose t`, which is `0`
for `t > n`. A binary word is the indicator of the set of positions carrying `1`. -/
theorem card_filter_digitSum_eq_choose (n t : ℕ) :
    #{w : Grid 2 n | digitSum w = t} = n.choose t := by
  calc
    #{w : Grid 2 n | digitSum w = t} = #(powersetCard t (univ : Finset (Fin n))) := by
      refine card_nbij' (fun w => ({i | w i = 1} : Finset (Fin n)))
        (fun s i => if i ∈ s then 1 else 0)
        (fun w hw => ?_) (fun s hs => ?_) (fun w _ => ?_) fun s _ => ?_
      · rw [mem_coe, mem_filter_univ] at hw
        rw [mem_coe, mem_powersetCard, ← hw, digitSum_eq_card_filter]
        exact ⟨subset_univ _, rfl⟩
      · rw [mem_coe, mem_powersetCard] at hs
        rw [mem_coe, mem_filter_univ, digitSum_eq_card_filter, ← hs.2]
        congr 1
        ext i
        simp
      · funext i
        simp only [mem_filter_univ]
        exact ite_eq_one_fin_two (w i)
      · ext i
        simp
    _ = n.choose t := by rw [card_powersetCard, card_univ, Fintype.card_fin]

end Grid

end Erdos1162

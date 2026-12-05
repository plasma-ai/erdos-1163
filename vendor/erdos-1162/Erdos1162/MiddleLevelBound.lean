module

public import Erdos1162.AntichainMiddleLevel
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Boolean cube bound for the middle level of a product of chains

In a product of nonempty finite chains with top rank `N`, the fraction of points in the middle level
is at most `N.choose (N / 2) / 2^N`, the corresponding fraction in the Boolean cube
(`two_pow_mul_card_filter_rank_half_le_pi_fin`). Equality holds when each factor has one or two
points. For the grid `[p]^n` with `p ≥ 1`, `Grid.two_pow_mul_middleLevelNumber_le` gives
`2^N * M(p, n) ≤ p^n * N.choose (N / 2)` with `N = n * (p - 1)`.
-/

@[expose] public section

/-!
# Middle levels of products of chains against the Boolean cube

Let `L = [ℓ 0] × ⋯ × [ℓ (r - 1)]` be a product of chains with all `ℓ i ≥ 1` and top rank
`N = ∑ i, (ℓ i - 1)`. Its middle level, of rank `N / 2`, holds at most the share
`N.choose (N / 2) / 2 ^ N` of its `∏ i, ℓ i` points, the share of the middle level of the Boolean
cube `[2]^N` of the same top rank:

  `2 ^ N * #{x | ∑ i, x i = N / 2} ≤ (∏ i, ℓ i) * N.choose (N / 2)`,

with equality when every `ℓ i` is `1` or `2`. For the grid `[p]^n` with `p ≥ 1` this reads
`2 ^ (n * (p - 1)) * M(p, n) ≤ p ^ n * (n * (p - 1)).choose (n * (p - 1) / 2)`.

The proof replaces a factor `[K + 1]` by the two factors `[K] × [2]`, which keeps the top rank and
multiplies the number of points by `2 * K / (K + 1)`, and shows that the share of the middle level
does not drop. Let `Z` be the product of the other factors, with top rank `M`, let
`m = (K + M) / 2`, and let `w i` be the number of points `z` of `Z` with `i + rk z = m`. The
middle level has `S = w 0 + ⋯ + w K` points before the replacement and `2 * S - w 0 - w K` after
it. Since `Z` has a symmetric chain decomposition, the end terms `w 0` and `w K` of this window
are its two smallest, so `w 0 + w K ≤ w i + w (K - i)` for every `i ≤ K`, and summing gives
`(K + 1) * (w 0 + w K) ≤ 2 * S`. Repeating the replacement turns a chain `[ℓ]` into the Boolean
cube `[2]^(ℓ - 1)`, and doing this for each factor turns `L` into `[2]^N`. So that one factor can
be replaced while the others stay, all counts are taken in products `L × Z` with an arbitrary
ranked set `Z` that has a symmetric chain decomposition.
-/

namespace Erdos1162

open Finset

universe u

variable {α β : Type*} {Z : Type u}

/-! ### Counting the points of a given rank in products -/

section Count

variable [Fintype α] [Fintype β] [Fintype Z]

/-- In a product `α × Z` ranked by `f a + g z`, the points of rank `m` are counted fibre by fibre
over `α`. -/
private theorem card_filter_prod_add (f : α → ℕ) (g : Z → ℕ) (m : ℕ) :
    #{x : α × Z | f x.1 + g x.2 = m} = ∑ a, #{z | f a + g z = m} := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

/-- Swapping the first two factors of `α × (β × Z)` keeps the number of points of each rank. -/
private theorem card_filter_prod_comm (f : α → ℕ) (g : β → ℕ) (rk : Z → ℕ) (m : ℕ) :
    #{x : α × (β × Z) | f x.1 + (g x.2.1 + rk x.2.2) = m} =
      #{x : β × (α × Z) | g x.1 + (f x.2.1 + rk x.2.2) = m} := by
  refine card_nbij' (fun x => (x.2.1, x.1, x.2.2)) (fun x => (x.2.1, x.1, x.2.2))
    (fun x hx => ?_) (fun x hx => ?_) (fun _ _ => rfl) fun _ _ => rfl
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    omega
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    omega

/-- A factor `[1]`, ranked by its single element `0`, does not change the number of points of a
given rank. -/
private theorem card_filter_prod_fin_one (f : α → ℕ) (m : ℕ) :
    #{x : α × Fin 1 | f x.1 + (x.2 : ℕ) = m} = #{a | f a = m} := by
  refine card_nbij' Prod.fst (fun a => (a, 0)) (fun x hx => ?_) (fun a ha => ?_)
    (fun x _ => Prod.ext rfl (Subsingleton.elim _ _)) fun _ _ => rfl
  · rw [mem_coe, mem_filter_univ] at hx ⊢
    rwa [Fin.val_eq_zero, add_zero] at hx
  · rw [mem_coe, mem_filter_univ] at ha ⊢
    rwa [Fin.val_zero, add_zero]

/-- Splitting off the first factor identifies `([ℓ 0] × ⋯ × [ℓ r]) × Z` with
`([ℓ 1] × ⋯ × [ℓ r]) × ([ℓ 0] × Z)`, keeping ranks. -/
private theorem card_filter_pi_fin_succ {r : ℕ} (ℓ : Fin (r + 1) → ℕ) (rk : Z → ℕ) (m : ℕ) :
    #{x : ((i : Fin (r + 1)) → Fin (ℓ i)) × Z | ∑ i, (x.1 i : ℕ) + rk x.2 = m} =
      #{x : ((i : Fin r) → Fin (ℓ i.succ)) × (Fin (ℓ 0) × Z) |
        ∑ i, (x.1 i : ℕ) + ((x.2.1 : ℕ) + rk x.2.2) = m} := by
  refine card_nbij' (fun x => (Fin.tail x.1, x.1 0, x.2))
    (fun x => (Fin.cons (α := fun i => Fin (ℓ i)) x.2.1 x.1, x.2.2)) (fun x hx => ?_)
    (fun x hx => ?_) (fun x _ => by simp) fun x _ => by simp
  · rw [mem_coe, mem_filter_univ, Fin.sum_univ_succ] at hx
    rw [mem_coe, mem_filter_univ]
    simp only [Fin.tail]
    omega
  · rw [mem_coe, mem_filter_univ] at hx
    rw [mem_coe, mem_filter_univ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

/-- The product of no chains, a single point of rank `0`, is the Boolean cube `[2]^0`. -/
private theorem card_filter_pi_fin_zero (ℓ : Fin 0 → ℕ) (rk : Z → ℕ) (m : ℕ) :
    #{x : ((i : Fin 0) → Fin (ℓ i)) × Z | ∑ i, (x.1 i : ℕ) + rk x.2 = m} =
      #{x : Grid 2 0 × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  rw [card_filter_prod_add (fun x : (i : Fin 0) → Fin (ℓ i) => ∑ i, (x i : ℕ)) rk m,
    card_filter_prod_add Grid.digitSum rk m]
  simp

/-- Prepending a digit identifies `[p]^k × ([p] × Z)` with `[p]^(k + 1) × Z`, keeping ranks. -/
private theorem card_filter_grid_prod_fin {p : ℕ} (k : ℕ) (rk : Z → ℕ) (m : ℕ) :
    #{x : Grid p k × (Fin p × Z) | Grid.digitSum x.1 + ((x.2.1 : ℕ) + rk x.2.2) = m} =
      #{x : Grid p (k + 1) × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  refine card_nbij' (fun x => (Fin.cons x.2.1 x.1, x.2.2)) (fun x => (Fin.tail x.1, x.1 0, x.2))
    (fun x hx => ?_) (fun x hx => ?_) (fun x _ => by simp) fun x _ => by simp
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    rw [Grid.digitSum_cons]
    omega
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    rw [Grid.digitSum_eq_add_digitSum_tail] at hx
    omega

/-- Concatenating words identifies `[p]^a × ([p]^b × Z)` with `[p]^n × Z` for `a + b = n`,
keeping ranks. -/
private theorem card_filter_grid_append {p a b n : ℕ} (hn : a + b = n) (rk : Z → ℕ) (m : ℕ) :
    #{x : Grid p a × (Grid p b × Z) | Grid.digitSum x.1 + (Grid.digitSum x.2.1 + rk x.2.2) = m} =
      #{x : Grid p n × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  subst hn
  have hsum (u : Grid p a) (v : Grid p b) :
      Grid.digitSum (Fin.append u v) = Grid.digitSum u + Grid.digitSum v := by
    simp [Grid.digitSum_def, Fin.sum_univ_add]
  refine card_nbij' (fun x => (Fin.append x.1 x.2.1, x.2.2))
    (fun x => (fun i => x.1 (Fin.castAdd b i), fun j => x.1 (Fin.natAdd a j), x.2))
    (fun x hx => ?_) (fun x hx => ?_) (fun x _ => by simp)
    fun x _ => by simp [Fin.append_castAdd_natAdd]
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    rw [hsum]
    omega
  · simp only [mem_coe, mem_filter_univ] at hx ⊢
    have := hsum (fun i => x.1 (Fin.castAdd b i)) fun j => x.1 (Fin.natAdd a j)
    rw [Fin.append_castAdd_natAdd] at this
    omega

/-- A chain `[1]` is the Boolean cube `[2]^0`, keeping ranks. -/
private theorem card_filter_fin_one_prod_eq_grid_zero (rk : Z → ℕ) (m : ℕ) :
    #{x : Fin 1 × Z | (x.1 : ℕ) + rk x.2 = m} =
      #{x : Grid 2 0 × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  rw [card_filter_prod_add (fun a : Fin 1 => (a : ℕ)) rk m, card_filter_prod_add Grid.digitSum rk m]
  simp

/-- A chain `[2]` is the Boolean cube `[2]^1`, keeping ranks. -/
private theorem card_filter_fin_two_prod_eq_grid_one (rk : Z → ℕ) (m : ℕ) :
    #{x : Fin 2 × Z | (x.1 : ℕ) + rk x.2 = m} =
      #{x : Grid 2 1 × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  refine card_nbij' (fun x => (fun _ => x.1, x.2)) (fun x => (x.1 0, x.2)) (fun x hx => ?_)
    (fun x hx => ?_) (fun _ _ => rfl) fun x _ => ?_
  · rw [mem_coe, mem_filter_univ] at hx ⊢
    simpa [Grid.digitSum_def] using hx
  · rw [mem_coe, mem_filter_univ] at hx ⊢
    simpa [Grid.digitSum_def] using hx
  · exact Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl

end Count

/-- Chaining two comparisons of shares: `a * x ≤ b * y` and `c * y ≤ d * z` give
`c * a * x ≤ d * b * z`. -/
private theorem mul_mul_le_mul_mul {a b c d x y z : ℕ} (h₁ : a * x ≤ b * y)
    (h₂ : c * y ≤ d * z) : c * a * x ≤ d * b * z :=
  calc
    c * a * x = c * (a * x) := mul_assoc c a x
    _ ≤ c * (b * y) := Nat.mul_le_mul_left c h₁
    _ = b * (c * y) := by ring
    _ ≤ b * (d * z) := Nat.mul_le_mul_left b h₂
    _ = d * b * z := by ring

/-! ### Replacing one chain by a Boolean cube -/

section Replacement

variable [PartialOrder Z] [Fintype Z] {rk : Z → ℕ} {M : ℕ}

/-- Replacing a factor `[K + 1]` by `[K] × [2]` keeps the top rank `K + M` and does not lower the
share of the middle level: `2 * K` times the middle level of `[K + 1] × Z` is at most `K + 1`
times the middle level of `[K] × [2] × Z`. With `w i` the number of points `z` of `Z` with
`i + rk z = m`, the two middle levels have `S = ∑ i ≤ K, w i` and `2 * S - w 0 - w K` points, and
the window `w 0, …, w K` has its two smallest terms at its ends. -/
private theorem two_mul_card_filter_fin_prod_le (h : HasSymmetricChainDecomposition rk M)
    (K : ℕ) :
    2 * K * #{x : Fin (K + 1) × Z | (x.1 : ℕ) + rk x.2 = (K + M) / 2} ≤
      (K + 1) *
        #{x : Fin K × (Fin 2 × Z) | (x.1 : ℕ) + ((x.2.1 : ℕ) + rk x.2.2) = (K + M) / 2} := by
  obtain ⟨k, chain, start, h⟩ := h
  set m := (K + M) / 2 with hm
  -- `w i` counts the points `z` of `Z` with `i + rk z = m`.
  set w : ℕ → ℕ := fun i => #{z : Z | i + rk z = m} with hw
  have hA : #{x : Fin (K + 1) × Z | (x.1 : ℕ) + rk x.2 = m} = ∑ i ∈ range (K + 1), w i := by
    rw [card_filter_prod_add (fun a : Fin (K + 1) => (a : ℕ)) rk m]
    exact Fin.sum_univ_eq_sum_range w (K + 1)
  have hB : #{x : Fin K × (Fin 2 × Z) | (x.1 : ℕ) + ((x.2.1 : ℕ) + rk x.2.2) = m} =
      ∑ i ∈ range K, (w i + w (i + 1)) := by
    rw [card_filter_prod_add (fun a : Fin K => (a : ℕ)) (fun y : Fin 2 × Z => (y.1 : ℕ) + rk y.2) m,
      ← Fin.sum_univ_eq_sum_range (fun i => w i + w (i + 1)) K]
    refine sum_congr rfl fun a _ => ?_
    simp only [← add_assoc]
    rw [card_filter_prod_add (fun b : Fin 2 => (a : ℕ) + b) rk m, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, add_zero]
    rfl
  -- The point counts `w i` in terms of the chains: chain `c` meets rank `m - i` when
  -- `start c + i ≤ m ≤ M - start c + i`.
  have hwc (i : ℕ) : w i = #{c | start c + i ≤ m ∧ m ≤ M - start c + i} := by
    by_cases hi : i ≤ m
    · calc
        w i = #{z : Z | rk z = m - i} := by
          change #{z : Z | i + rk z = m} = _
          congr 1
          exact filter_congr fun z _ => by omega
        _ = #{c | start c ≤ m - i ∧ m - i ≤ M - start c} := h.card_filter_rank_eq _
        _ = #{c | start c + i ≤ m ∧ m ≤ M - start c + i} := by
          congr 1
          exact filter_congr fun c _ => by omega
    · have hw₀ : w i = 0 := by
        change #{z : Z | i + rk z = m} = 0
        rw [card_eq_zero, filter_eq_empty_iff]
        intro z _ hz
        omega
      rw [hw₀, eq_comm, card_eq_zero, filter_eq_empty_iff]
      intro c _ hc
      omega
  -- The end terms of the window are its two smallest, chain by chain.
  have hpair (i : ℕ) (hi : i ≤ K) : w 0 + w K ≤ w i + w (K - i) := by
    rw [hwc 0, hwc K, hwc i, hwc (K - i), card_filter, card_filter, card_filter, card_filter,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have := h.two_mul_start_le c
    split_ifs <;> omega
  have hrefl : ∑ i ∈ range (K + 1), w (K - i) = ∑ i ∈ range (K + 1), w i :=
    (sum_congr rfl fun i _ => by rw [show K - i = K + 1 - 1 - i by omega]).trans
      (sum_range_reflect w (K + 1))
  have hsum : (K + 1) * (w 0 + w K) ≤ 2 * ∑ i ∈ range (K + 1), w i := by
    calc
      (K + 1) * (w 0 + w K) = ∑ _i ∈ range (K + 1), (w 0 + w K) := by
        rw [sum_const, card_range, smul_eq_mul]
      _ ≤ ∑ i ∈ range (K + 1), (w i + w (K - i)) :=
        sum_le_sum fun i hi => hpair i (Nat.lt_succ_iff.mp (mem_range.mp hi))
      _ = 2 * ∑ i ∈ range (K + 1), w i := by rw [sum_add_distrib, hrefl, two_mul]
  have hsplit : ∑ i ∈ range K, (w i + w (i + 1)) + (w 0 + w K) =
      2 * ∑ i ∈ range (K + 1), w i := by
    rw [sum_add_distrib, two_mul]
    nth_rewrite 1 [sum_range_succ]
    rw [sum_range_succ']
    ring
  rw [hA, hB]
  generalize ∑ i ∈ range (K + 1), w i = S at hsum hsplit ⊢
  generalize ∑ i ∈ range K, (w i + w (i + 1)) = T at hsplit ⊢
  generalize w 0 + w K = e at hsum hsplit
  have h₃ : K * (T + e) = K * (2 * S) := by rw [hsplit]
  nlinarith

/-- Replacing a factor `[k + 1]` by the Boolean cube `[2]^k` keeps the top rank `k + M` and does
not lower the share of the middle level. -/
private theorem two_pow_mul_card_filter_fin_succ_prod_le (k : ℕ)
    (h : HasSymmetricChainDecomposition rk M) :
    2 ^ k * #{x : Fin (k + 1) × Z | (x.1 : ℕ) + rk x.2 = (k + M) / 2} ≤
      (k + 1) * #{x : Grid 2 k × Z | Grid.digitSum x.1 + rk x.2 = (k + M) / 2} := by
  induction k generalizing Z M with
  | zero =>
    rw [card_filter_fin_one_prod_eq_grid_zero]
    simp
  | succ k ih =>
    have hih := ih ((hasSymmetricChainDecomposition_fin (by norm_num : 1 ≤ 2)).prod h)
    rw [show k + (2 - 1 + M) = k + 1 + M by omega, card_filter_grid_prod_fin] at hih
    have := mul_mul_le_mul_mul (two_mul_card_filter_fin_prod_le h (k + 1)) hih
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k + 1)
    convert this using 1 <;> ring

/-- Replacing a factor `[ℓ]` with `ℓ ≥ 1` by the Boolean cube `[2]^(ℓ - 1)` keeps the top rank
`ℓ - 1 + M` and does not lower the share of the middle level. -/
private theorem two_pow_mul_card_filter_fin_prod_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h : HasSymmetricChainDecomposition rk M) :
    2 ^ (ℓ - 1) * #{x : Fin ℓ × Z | (x.1 : ℕ) + rk x.2 = (ℓ - 1 + M) / 2} ≤
      ℓ * #{x : Grid 2 (ℓ - 1) × Z | Grid.digitSum x.1 + rk x.2 = (ℓ - 1 + M) / 2} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel]
  exact two_pow_mul_card_filter_fin_succ_prod_le k h

/-- The share of the middle level of `([ℓ 0] × ⋯ × [ℓ (r - 1)]) × Z` is at most that of
`[2]^N × Z`, where `N = ∑ i, (ℓ i - 1)`; both products have top rank `N + M`. -/
private theorem two_pow_mul_card_filter_pi_fin_prod_le {r : ℕ} (ℓ : Fin r → ℕ)
    (hℓ : ∀ i, 1 ≤ ℓ i) (N : ℕ) (hN : ∑ i, (ℓ i - 1) = N)
    (h : HasSymmetricChainDecomposition rk M) :
    2 ^ N * #{x : ((i : Fin r) → Fin (ℓ i)) × Z | ∑ i, (x.1 i : ℕ) + rk x.2 = (N + M) / 2} ≤
      (∏ i, ℓ i) * #{x : Grid 2 N × Z | Grid.digitSum x.1 + rk x.2 = (N + M) / 2} := by
  induction r generalizing N Z M with
  | zero =>
    rw [Fin.sum_univ_zero] at hN
    subst hN
    rw [card_filter_pi_fin_zero]
    simp
  | succ r ih =>
    set N' := ∑ i : Fin r, (ℓ i.succ - 1)
    have hN₀ : ℓ 0 - 1 + N' = N := by rw [← hN, Fin.sum_univ_succ]
    have hih := ih (fun i => ℓ i.succ) (fun i => hℓ i.succ) N' rfl
      ((hasSymmetricChainDecomposition_fin (hℓ 0)).prod h)
    rw [show N' + (ℓ 0 - 1 + M) = N + M by omega,
      card_filter_prod_comm Grid.digitSum (fun a : Fin (ℓ 0) => (a : ℕ)) rk] at hih
    have hG := (Grid.hasSymmetricChainDecomposition (p := 2) (by norm_num) N').prod h
    rw [show N' * (2 - 1) = N' by simp] at hG
    have hF := two_pow_mul_card_filter_fin_prod_le (hℓ 0) hG
    rw [show ℓ 0 - 1 + (N' + M) = N + M by omega] at hF
    have h2N : 2 ^ N = 2 ^ (ℓ 0 - 1) * 2 ^ N' := by rw [← hN₀, pow_add]
    rw [card_filter_pi_fin_succ ℓ rk, ← card_filter_grid_append hN₀ rk, Fin.prod_univ_succ, h2N]
    exact mul_mul_le_mul_mul hih hF

end Replacement

/-- If every `ℓ i` is `1` or `2`, then `([ℓ 0] × ⋯ × [ℓ (r - 1)]) × Z` and `[2]^N × Z`, where
`N = ∑ i, (ℓ i - 1)`, have equally many points of each rank. -/
private theorem card_filter_pi_fin_prod_eq [Fintype Z] {r : ℕ} (ℓ : Fin r → ℕ)
    (hℓ : ∀ i, ℓ i = 1 ∨ ℓ i = 2) (N : ℕ) (hN : ∑ i, (ℓ i - 1) = N) (rk : Z → ℕ) (m : ℕ) :
    #{x : ((i : Fin r) → Fin (ℓ i)) × Z | ∑ i, (x.1 i : ℕ) + rk x.2 = m} =
      #{x : Grid 2 N × Z | Grid.digitSum x.1 + rk x.2 = m} := by
  induction r generalizing N Z with
  | zero =>
    rw [Fin.sum_univ_zero] at hN
    subst hN
    exact card_filter_pi_fin_zero ℓ rk m
  | succ r ih =>
    set N' := ∑ i : Fin r, (ℓ i.succ - 1)
    have hN₀ : ℓ 0 - 1 + N' = N := by rw [← hN, Fin.sum_univ_succ]
    rw [card_filter_pi_fin_succ ℓ rk,
      ih (fun i => ℓ i.succ) (fun i => hℓ i.succ) N' rfl
        fun y : Fin (ℓ 0) × Z => (y.1 : ℕ) + rk y.2,
      card_filter_prod_comm Grid.digitSum (fun a : Fin (ℓ 0) => (a : ℕ)) rk]
    rcases hℓ 0 with h₀ | h₀
    · rw [← card_filter_grid_append (a := 0) (by omega : 0 + N' = N) rk, h₀,
        card_filter_fin_one_prod_eq_grid_zero
          fun y : Grid 2 N' × Z => Grid.digitSum y.1 + rk y.2]
    · rw [← card_filter_grid_append (a := 1) (by omega : 1 + N' = N) rk, h₀,
        card_filter_fin_two_prod_eq_grid_one
          fun y : Grid 2 N' × Z => Grid.digitSum y.1 + rk y.2]

/-! ### The bound -/

/-- The middle level of a product of chains `[ℓ 0] × ⋯ × [ℓ (r - 1)]` with all `ℓ i ≥ 1` holds at
most the share of the middle level of the Boolean cube `[2]^N` with the same top rank
`N = ∑ i, (ℓ i - 1)`: `2 ^ N * #{x | ∑ i, x i = N / 2} ≤ (∏ i, ℓ i) * N.choose (N / 2)`. -/
theorem two_pow_mul_card_filter_rank_half_le_pi_fin {r : ℕ} (ℓ : Fin r → ℕ)
    (hℓ : ∀ i, 1 ≤ ℓ i) :
    2 ^ (∑ i, (ℓ i - 1)) *
        #{x : (i : Fin r) → Fin (ℓ i) | ∑ i, (x i : ℕ) = (∑ i, (ℓ i - 1)) / 2} ≤
      (∏ i, ℓ i) * (∑ i, (ℓ i - 1)).choose ((∑ i, (ℓ i - 1)) / 2) := by
  have h := two_pow_mul_card_filter_pi_fin_prod_le ℓ hℓ _ rfl
    (hasSymmetricChainDecomposition_fin le_rfl)
  rwa [Nat.sub_self, add_zero,
    card_filter_prod_fin_one (fun x : (i : Fin r) → Fin (ℓ i) => ∑ i, (x i : ℕ)),
    card_filter_prod_fin_one Grid.digitSum, Grid.card_filter_digitSum_eq_choose] at h

/-- The bound `2 ^ N * #{x | ∑ i, x i = N / 2} ≤ (∏ i, ℓ i) * N.choose (N / 2)` is an equality
when every `ℓ i` is `1` or `2`. -/
theorem two_pow_mul_card_filter_rank_half_eq_pi_fin {r : ℕ} (ℓ : Fin r → ℕ)
    (hℓ : ∀ i, ℓ i = 1 ∨ ℓ i = 2) :
    2 ^ (∑ i, (ℓ i - 1)) *
        #{x : (i : Fin r) → Fin (ℓ i) | ∑ i, (x i : ℕ) = (∑ i, (ℓ i - 1)) / 2} =
      (∏ i, ℓ i) * (∑ i, (ℓ i - 1)).choose ((∑ i, (ℓ i - 1)) / 2) := by
  have h := card_filter_pi_fin_prod_eq ℓ hℓ _ rfl (fun i : Fin 1 => (i : ℕ))
    ((∑ i, (ℓ i - 1)) / 2)
  rw [card_filter_prod_fin_one (fun x : (i : Fin r) → Fin (ℓ i) => ∑ i, (x i : ℕ)),
    card_filter_prod_fin_one Grid.digitSum, Grid.card_filter_digitSum_eq_choose] at h
  have hprod : ∏ i, ℓ i = 2 ^ ∑ i, (ℓ i - 1) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    rcases hℓ i with h | h <;> simp [h]
  rw [h, hprod]

/-- For `p ≥ 1` and `N = n * (p - 1)`, the middle level of the grid `[p]^n` holds at most the share
of the middle level of the Boolean cube `[2]^N`: `2 ^ N * M(p, n) ≤ p ^ n * N.choose (N / 2)`. -/
theorem Grid.two_pow_mul_middleLevelNumber_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    2 ^ (n * (p - 1)) * Grid.middleLevelNumber p n ≤
      p ^ n * (n * (p - 1)).choose (n * (p - 1) / 2) := by
  have h := two_pow_mul_card_filter_rank_half_le_pi_fin (fun _ : Fin n => p) fun _ => hp
  simp only [sum_const, prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

end Erdos1162

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Preorder.Chain

/-!
# Symmetric chain decompositions and rank numbers

`IsSymmetricChainDecomposition` records the chain of each point and the starting rank of each chain.
The decomposition carries over along rank-preserving order isomorphisms and bijections of chain
indices. In a finite ranked set with such a decomposition, the number of points of rank `t` counts
the chains whose rank interval contains `t` (`IsSymmetricChainDecomposition.card_filter_rank_eq`),
so the rank numbers are symmetric and attain their maximum at the middle level, with one point per
chain.
-/

@[expose] public section

/-!
# Symmetric chain decompositions

A ranked set `(P, rk, N)` is a finite partial order `P` with a rank function `rk : P → ℕ` and a
top rank `N`. No relation between the order and the rank is assumed. Its level of rank `t` is the
set of points of rank `t`, written `#{x | rk x = t}` when counted, and its middle level is the
level of rank `N / 2`.

A symmetric chain decomposition, in the sense of de Bruijn, van Ebbenhorst Tengbergen and
Kruyswijk, partitions `P` into chains `x_a ≤ x_{a+1} ≤ ⋯ ≤ x_{N-a}` with `rk x_i = i` and
`2 * a ≤ N`. We record it by the map `chain` sending each point to the index of its chain,
together with the starting rank `start c` of each chain `c`.

This file proves that a decomposition carries over along an isomorphism of ranked sets, and
computes the rank numbers of a ranked set with a decomposition: they vanish above `N`, are
symmetric about `N / 2`, increase up to the middle level, and the middle level has one point on
each chain.
-/

namespace Erdos1162

open Finset

variable {P Q ι κ : Type*}

/-- `chain` and `start` form a symmetric chain decomposition of the ranked set `(P, rk, N)`. The
chain with index `c` has starting rank `start c` with `2 * start c ≤ N`; the ranks of its points
are exactly `start c, start c + 1, …, N - start c`, each the rank of exactly one of its points;
and two of its points are ordered as their ranks are. -/
structure IsSymmetricChainDecomposition [PartialOrder P] (rk : P → ℕ) (N : ℕ) (chain : P → ι)
    (start : ι → ℕ) : Prop where
  /-- Every chain `c` has `2 * start c ≤ N`. -/
  two_mul_start_le (c : ι) : 2 * start c ≤ N
  /-- Every point has rank at least the starting rank of its chain. -/
  start_le_rank (x : P) : start (chain x) ≤ rk x
  /-- Every point `x` has `rk x ≤ N - start (chain x)`. -/
  rank_le_sub_start (x : P) : rk x ≤ N - start (chain x)
  /-- A chain `c` has a point of each rank `t` with `start c ≤ t ≤ N - start c`. -/
  exists_rank (c : ι) (t : ℕ) : start c ≤ t → t ≤ N - start c → ∃ x, chain x = c ∧ rk x = t
  /-- Two points of one chain satisfy `x ≤ y` when `rk x ≤ rk y`. -/
  le_of_rank_le {x y : P} : chain x = chain y → rk x ≤ rk y → x ≤ y

/-- The ranked set `(P, rk, N)` has a symmetric chain decomposition, with its chains indexed by
`Fin k` for some `k`. -/
def HasSymmetricChainDecomposition [PartialOrder P] (rk : P → ℕ) (N : ℕ) : Prop :=
  ∃ (k : ℕ) (chain : P → Fin k) (start : Fin k → ℕ),
    IsSymmetricChainDecomposition rk N chain start

namespace IsSymmetricChainDecomposition

variable [PartialOrder P] {rk : P → ℕ} {N : ℕ} {chain : P → ι} {start : ι → ℕ}

/-- Every point has rank at most the top rank `N`. -/
theorem rank_le (h : IsSymmetricChainDecomposition rk N chain start) (x : P) : rk x ≤ N :=
  (h.rank_le_sub_start x).trans (Nat.sub_le N _)

/-- Two points of one chain with the same rank are equal. -/
theorem eq_of_rank_eq (h : IsSymmetricChainDecomposition rk N chain start) {x y : P}
    (hc : chain x = chain y) (hr : rk x = rk y) : x = y :=
  le_antisymm (h.le_of_rank_le hc hr.le) (h.le_of_rank_le hc.symm hr.ge)

/-- A chain `c` has exactly one point of rank `t` when `start c ≤ t ≤ N - start c`. -/
theorem existsUnique_rank (h : IsSymmetricChainDecomposition rk N chain start) (c : ι) {t : ℕ}
    (h₁ : start c ≤ t) (h₂ : t ≤ N - start c) : ∃! x, chain x = c ∧ rk x = t := by
  obtain ⟨x, hx⟩ := h.exists_rank c t h₁ h₂
  exact ⟨x, hx, fun y hy => h.eq_of_rank_eq (hy.1.trans hx.1.symm) (hy.2.trans hx.2.symm)⟩

/-- Each chain has exactly one point in the middle level. -/
theorem existsUnique_rank_half (h : IsSymmetricChainDecomposition rk N chain start) (c : ι) :
    ∃! x, chain x = c ∧ rk x = N / 2 := by
  have := h.two_mul_start_le c
  exact h.existsUnique_rank c (by omega) (by omega)

/-- The points of one chain of the decomposition form a chain of the partial order. -/
theorem isChain_preimage (h : IsSymmetricChainDecomposition rk N chain start) (c : ι) :
    IsChain (· ≤ ·) (chain ⁻¹' {c}) := by
  intro x hx y hy _
  have hxy : chain x = chain y := hx.trans hy.symm
  rcases le_total (rk x) (rk y) with hr | hr
  · exact Or.inl (h.le_of_rank_le hxy hr)
  · exact Or.inr (h.le_of_rank_le hxy.symm hr)

/-- A symmetric chain decomposition carries over along an isomorphism of ranked sets: an order
isomorphism `e` with `rkQ (e x) = rk x`. -/
theorem of_orderIso [PartialOrder Q] {rkQ : Q → ℕ}
    (h : IsSymmetricChainDecomposition rk N chain start) (e : P ≃o Q)
    (he : ∀ x, rkQ (e x) = rk x) :
    IsSymmetricChainDecomposition rkQ N (chain ∘ e.symm) start := by
  have hrk (y : Q) : rkQ y = rk (e.symm y) := by rw [← he, e.apply_symm_apply]
  refine ⟨h.two_mul_start_le, fun y => ?_, fun y => ?_, fun c t h₁ h₂ => ?_, fun hc hr => ?_⟩
  · rw [hrk]
    exact h.start_le_rank _
  · rw [hrk]
    exact h.rank_le_sub_start _
  · obtain ⟨x, hx, hxt⟩ := h.exists_rank c t h₁ h₂
    exact ⟨e x, by simpa using hx, by rw [he, hxt]⟩
  · rw [hrk, hrk] at hr
    exact e.symm.le_iff_le.mp (h.le_of_rank_le hc hr)

/-- Relabelling the chains along a bijection of index sets keeps a symmetric chain
decomposition. -/
theorem comp_equiv (h : IsSymmetricChainDecomposition rk N chain start) (e : ι ≃ κ) :
    IsSymmetricChainDecomposition rk N (e ∘ chain) (start ∘ e.symm) := by
  refine ⟨fun c => h.two_mul_start_le _, fun x => ?_, fun x => ?_, fun c t h₁ h₂ => ?_,
    fun hc hr => h.le_of_rank_le (e.injective hc) hr⟩
  · simpa using h.start_le_rank x
  · simpa using h.rank_le_sub_start x
  · obtain ⟨x, hx, hxt⟩ := h.exists_rank (e.symm c) t h₁ h₂
    exact ⟨x, by simp [hx], hxt⟩

/-- A symmetric chain decomposition with finitely many chains gives one indexed by some
`Fin k`. -/
theorem hasSymmetricChainDecomposition [Finite ι]
    (h : IsSymmetricChainDecomposition rk N chain start) : HasSymmetricChainDecomposition rk N := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨k, e ∘ chain, start ∘ e.symm, h.comp_equiv e⟩

/-! ### Rank numbers -/

variable [Fintype P]

/-- The rank number `#{x | rk x = t}` is the number of chains `c` with
`start c ≤ t ≤ N - start c`: each such chain has exactly one point of rank `t`
(`existsUnique_rank`), and no other chain has one. -/
theorem card_filter_rank_eq [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start)
    (t : ℕ) : #{x | rk x = t} = #{c | start c ≤ t ∧ t ≤ N - start c} := by
  refine card_bij (fun x _ => chain x) (fun x hx => ?_) (fun x hx y hy hxy => ?_) fun c hc => ?_
  · rw [mem_filter_univ] at hx ⊢
    exact ⟨hx ▸ h.start_le_rank x, hx ▸ h.rank_le_sub_start x⟩
  · rw [mem_filter_univ] at hx hy
    exact h.eq_of_rank_eq hxy (hx.trans hy.symm)
  · rw [mem_filter_univ] at hc
    obtain ⟨x, hx, hxt⟩ := h.exists_rank c t hc.1 hc.2
    exact ⟨x, (mem_filter_univ x).mpr hxt, hx⟩

/-- The rank number of a rank `t > N` is zero. -/
theorem card_filter_rank_eq_zero (h : IsSymmetricChainDecomposition rk N chain start) {t : ℕ}
    (ht : N < t) : #{x | rk x = t} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  have := h.rank_le x
  omega

/-- The rank numbers are symmetric: ranks `N - t` and `t` have equally many points for
`t ≤ N`. -/
theorem card_filter_rank_sub [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start)
    {t : ℕ} (ht : t ≤ N) : #{x | rk x = N - t} = #{x | rk x = t} := by
  rw [h.card_filter_rank_eq, h.card_filter_rank_eq]
  congr 1
  refine filter_congr fun c _ => ?_
  have := h.two_mul_start_le c
  omega

/-- The rank numbers increase up to the middle: rank `s` has at most as many points as rank `t`
when `s ≤ t ≤ N / 2`. -/
theorem card_filter_rank_mono [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N / 2) : #{x | rk x = s} ≤ #{x | rk x = t} := by
  rw [h.card_filter_rank_eq, h.card_filter_rank_eq]
  refine card_le_card fun c hc => ?_
  rw [mem_filter_univ] at hc ⊢
  have := h.two_mul_start_le c
  omega

/-- The middle level has one point on each chain, so its size is the number of chains. -/
theorem card_filter_rank_half [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start) :
    #{x | rk x = N / 2} = Fintype.card ι := by
  rw [h.card_filter_rank_eq, filter_true_of_mem, card_univ]
  intro c _
  have := h.two_mul_start_le c
  omega

/-- No level is larger than the middle level. -/
theorem card_filter_rank_le_half [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start)
    (t : ℕ) : #{x | rk x = t} ≤ #{x | rk x = N / 2} := by
  rw [h.card_filter_rank_half, h.card_filter_rank_eq, ← card_univ]
  exact card_filter_le _ _

end IsSymmetricChainDecomposition

namespace HasSymmetricChainDecomposition

variable [PartialOrder P] {rk : P → ℕ} {N : ℕ}

/-- A symmetric chain decomposition carries over along an isomorphism of ranked sets: an order
isomorphism `e` with `rkQ (e x) = rk x`. -/
theorem of_orderIso [PartialOrder Q] {rkQ : Q → ℕ} (h : HasSymmetricChainDecomposition rk N)
    (e : P ≃o Q) (he : ∀ x, rkQ (e x) = rk x) : HasSymmetricChainDecomposition rkQ N := by
  obtain ⟨k, chain, start, h⟩ := h
  exact ⟨k, _, _, h.of_orderIso e he⟩

variable [Fintype P]

/-- In a ranked set with a symmetric chain decomposition, the rank number of a rank `t > N` is
zero. -/
theorem card_filter_rank_eq_zero (h : HasSymmetricChainDecomposition rk N) {t : ℕ}
    (ht : N < t) : #{x | rk x = t} = 0 := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_filter_rank_eq_zero ht

/-- In a ranked set with a symmetric chain decomposition, ranks `N - t` and `t` have equally
many points for `t ≤ N`. -/
theorem card_filter_rank_sub (h : HasSymmetricChainDecomposition rk N) {t : ℕ} (ht : t ≤ N) :
    #{x | rk x = N - t} = #{x | rk x = t} := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_filter_rank_sub ht

/-- In a ranked set with a symmetric chain decomposition, rank `s` has at most as many points as
rank `t` when `s ≤ t ≤ N / 2`. -/
theorem card_filter_rank_mono (h : HasSymmetricChainDecomposition rk N) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ N / 2) : #{x | rk x = s} ≤ #{x | rk x = t} := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_filter_rank_mono hst ht

/-- In a ranked set with a symmetric chain decomposition, no level has more points than the
middle level, of rank `N / 2`. -/
theorem card_filter_rank_le_half (h : HasSymmetricChainDecomposition rk N) (t : ℕ) :
    #{x | rk x = t} ≤ #{x | rk x = N / 2} := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_filter_rank_le_half t

end HasSymmetricChainDecomposition

end Erdos1162

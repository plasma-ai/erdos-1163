module

public import Erdos1162.SymmetricChainDecomposition
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Tuple

/-!
# Symmetric chain decompositions of products of chains

Given symmetric chain decompositions of two ranked sets, `HasSymmetricChainDecomposition.prod`
partitions each rectangle formed by a pair of chains into hooks, yielding a symmetric chain
decomposition for the sum of the ranks. A nonempty `Fin ℓ` forms a single symmetric chain, so every
finite product of such chains has a symmetric chain decomposition with coordinate sum as rank and
top rank `∑ i, (ℓ i - 1)` (`hasSymmetricChainDecomposition_pi_fin`).
-/

@[expose] public section

/-!
# Products of chains

The chain `[ℓ] = Fin ℓ`, ranked by its elements, is a single symmetric chain. The product of two
ranked sets with symmetric chain decompositions has one, following de Bruijn, van Ebbenhorst
Tengbergen and Kruyswijk: the product of a chain of `P` of length `m` and a chain of `Q` of
length `k` is a rectangle `[m] × [k]`, which splits into `min m k` hooks. Hook `h` climbs from
`(h, 0)` to `(h, k - 1 - h)` and then runs to `(m - 1, k - 1 - h)`, so the point `(i, j)` lies on
hook `min i (k - 1 - j)`. By induction on the number of factors, every product of chains
`[ℓ 0] × ⋯ × [ℓ (r - 1)]` with all `ℓ i ≥ 1` has a symmetric chain decomposition.
-/

namespace Erdos1162

open Finset

variable {P Q ι κ : Type*}

/-- The chain `[ℓ] = Fin ℓ` with `ℓ ≥ 1`, ranked by its elements with top rank `ℓ - 1`, is a
single symmetric chain of starting rank `0`. -/
theorem isSymmetricChainDecomposition_fin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsSymmetricChainDecomposition (fun i : Fin ℓ => (i : ℕ)) (ℓ - 1) (fun _ => (0 : Fin 1))
      fun _ => 0 where
  two_mul_start_le _ := by omega
  start_le_rank _ := Nat.zero_le _
  rank_le_sub_start i := by
    have := i.isLt
    omega
  exists_rank _ t _ ht := ⟨⟨t, by omega⟩, Subsingleton.elim _ _, rfl⟩
  le_of_rank_le _ hr := Fin.le_iff_val_le_val.mpr hr

/-- The chain `[ℓ] = Fin ℓ` with `ℓ ≥ 1`, ranked by its elements, has a symmetric chain
decomposition with top rank `ℓ - 1`. -/
theorem hasSymmetricChainDecomposition_fin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasSymmetricChainDecomposition (fun i : Fin ℓ => (i : ℕ)) (ℓ - 1) :=
  ⟨1, _, _, isSymmetricChainDecomposition_fin hℓ⟩

section Prod

variable [PartialOrder P] [PartialOrder Q] {rkP : P → ℕ} {rkQ : Q → ℕ} {N M : ℕ}
  {chainP : P → ι} {startP : ι → ℕ} {chainQ : Q → κ} {startQ : κ → ℕ}

/-- The hook through `z` of the rectangle formed by the chain of `z.1` and the chain of `z.2`. If
`z.1` is `i` steps above the start of its chain and `z.2` is `j` steps below the top of its chain,
the hook is `min i j`. A hook is recorded by the two chains and its number `h`, which satisfies
`h + 2 * startP c ≤ N` and `h + 2 * startQ d ≤ M`. -/
private def prodHook (hP : IsSymmetricChainDecomposition rkP N chainP startP)
    (hQ : IsSymmetricChainDecomposition rkQ M chainQ startQ) (z : P × Q) :
    {c : ι × κ × Fin (N + 1) //
      (c.2.2 : ℕ) + 2 * startP c.1 ≤ N ∧ (c.2.2 : ℕ) + 2 * startQ c.2.1 ≤ M} :=
  ⟨(chainP z.1, chainQ z.2,
      ⟨min (rkP z.1 - startP (chainP z.1)) (M - startQ (chainQ z.2) - rkQ z.2), by
        have := hP.start_le_rank z.1
        have := hP.rank_le_sub_start z.1
        omega⟩), by
    have := hP.start_le_rank z.1
    have := hP.rank_le_sub_start z.1
    have := hQ.start_le_rank z.2
    have := hQ.two_mul_start_le (chainQ z.2)
    dsimp only
    omega⟩

/-- The hooks of the rectangles of pairs of chains form a symmetric chain decomposition of the
product. The hook `h` of the chains `c` and `d` starts at rank `startP c + startQ d + h`. -/
private theorem isSymmetricChainDecomposition_prod
    (hP : IsSymmetricChainDecomposition rkP N chainP startP)
    (hQ : IsSymmetricChainDecomposition rkQ M chainQ startQ) :
    IsSymmetricChainDecomposition (fun z : P × Q => rkP z.1 + rkQ z.2) (N + M) (prodHook hP hQ)
      fun c => startP c.1.1 + startQ c.1.2.1 + c.1.2.2 := by
  refine ⟨fun c => ?_, fun z => ?_, fun z => ?_, fun c t h₁ h₂ => ?_, fun {z z'} hc hr => ?_⟩
  · obtain ⟨⟨c, d, h⟩, hb⟩ := c
    dsimp only at hb ⊢
    omega
  · have := hP.start_le_rank z.1
    have := hQ.start_le_rank z.2
    dsimp only [prodHook]
    omega
  · have := hP.start_le_rank z.1
    have := hP.rank_le_sub_start z.1
    have := hQ.start_le_rank z.2
    have := hQ.rank_le_sub_start z.2
    dsimp only [prodHook]
    omega
  · obtain ⟨⟨c, d, h⟩, hb⟩ := c
    dsimp only at hb h₁ h₂
    have := hP.two_mul_start_le c
    have := hQ.two_mul_start_le d
    -- The point of rank `t` on hook `h` sits at position `h` of the chain `c` while the hook
    -- climbs the chain `d`, and moves up the chain `c` once it reaches position
    -- `M - 2 * startQ d - h` of `d`.
    obtain ⟨x, hx, hxt⟩ := hP.exists_rank c (startP c + h + (t + startQ d - (startP c + M)))
      (by omega) (by omega)
    obtain ⟨y, hy, hyt⟩ := hQ.exists_rank d (t - (startP c + h + (t + startQ d - (startP c + M))))
      (by omega) (by omega)
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [prodHook, hx, hy, hxt, hyt, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff,
        true_and]
      omega
    · change rkP x + rkQ y = t
      omega
  · simp only [prodHook, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at hc
    obtain ⟨hc₁, hc₂, hh⟩ := hc
    have h₁ := hP.start_le_rank z.1
    have h₂ := hP.rank_le_sub_start z.1
    have := hP.start_le_rank z'.1
    have := hP.rank_le_sub_start z'.1
    have h₃ := hQ.start_le_rank z.2
    have h₄ := hQ.rank_le_sub_start z.2
    have := hQ.start_le_rank z'.2
    have := hQ.rank_le_sub_start z'.2
    rw [hc₁, hc₂] at hh
    rw [hc₁] at h₁ h₂
    rw [hc₂] at h₃ h₄
    exact Prod.le_def.mpr ⟨hP.le_of_rank_le hc₁ (by omega), hQ.le_of_rank_le hc₂ (by omega)⟩

/-- The product of ranked sets with symmetric chain decompositions, with the componentwise order,
the sum of the ranks and the sum of the top ranks, has a symmetric chain decomposition. -/
theorem HasSymmetricChainDecomposition.prod (hP : HasSymmetricChainDecomposition rkP N)
    (hQ : HasSymmetricChainDecomposition rkQ M) :
    HasSymmetricChainDecomposition (fun z : P × Q => rkP z.1 + rkQ z.2) (N + M) := by
  obtain ⟨k, chainP, startP, hP⟩ := hP
  obtain ⟨l, chainQ, startQ, hQ⟩ := hQ
  exact (isSymmetricChainDecomposition_prod hP hQ).hasSymmetricChainDecomposition

end Prod

/-- Every product of chains `[ℓ 0] × ⋯ × [ℓ (r - 1)]` with all `ℓ i ≥ 1`, with the componentwise
order and the sum of the coordinates as rank, has a symmetric chain decomposition with top rank
`∑ i, (ℓ i - 1)`. -/
theorem hasSymmetricChainDecomposition_pi_fin {r : ℕ} (ℓ : Fin r → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) :
    HasSymmetricChainDecomposition (fun x : (i : Fin r) → Fin (ℓ i) => ∑ i, (x i : ℕ))
      (∑ i, (ℓ i - 1)) := by
  induction r with
  | zero =>
    refine ⟨1, fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => Nat.zero_le _,
      fun _ => by simp, fun _ t _ ht => ⟨fun i => i.elim0, Subsingleton.elim _ _, ?_⟩,
      fun _ _ => (Subsingleton.elim _ _).le⟩
    simp only [univ_eq_empty, sum_empty, Nat.sub_zero] at ht ⊢
    omega
  | succ r ih =>
    have h := (hasSymmetricChainDecomposition_fin (hℓ 0)).prod
      (ih (fun i => ℓ i.succ) fun i => hℓ i.succ)
    rw [Fin.sum_univ_succ]
    refine h.of_orderIso (Fin.consOrderIso fun i => Fin (ℓ i)) fun z => ?_
    simp [Fin.sum_univ_succ]

end Erdos1162

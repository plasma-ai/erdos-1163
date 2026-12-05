module

public import Erdos1162.CyclicBlockCoordinateExistence
public import Erdos1162.TransitiveNilpotentNormalGeneration
import Erdos1162.NumberedGroup
import Erdos1162.PrimeTranslationNormalRank
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normal generation in transitive groups of prime-power order.

Let `p` be a prime and `U ≤ Sym(X)` a transitive `p`-group on a finite set of `n` points. Every
normal subgroup `N` of `U` has `d_U(N) ≤ ⌊n / p⌋`, and `d_U(N) ≤ 2n / p²` unless `n = p`. As `X`
is one orbit of the `p`-group `U`, `n = p^k`, and the proof is by induction on `k`. For `k ≥ 1`,
a central element of order `p` gives cyclic block coordinates of modulus `p`, and the block
permutation map `π` sends `U` onto a transitive `p`-group on `p^(k-1)` blocks. The normal
generation number of `N` is at most that of `π(N)` in `π(U)` plus that of `N ∩ ker π` in `U`. The
first term is bounded by induction. The second is at most `1` when there is one block, and at
most `p^(k-2)` otherwise, because a central element of order `p` of `π(U)` fixes no block; both
are the bounds on normal generation inside the block kernel (`normalGen_le_card` and
`normalGen_le_div_of_free_top`). This gives the level bound `0, 1, 2, 2p, 2p², …` at
`k = 0, 1, 2, 3, 4, …`, which is at most `n / p` and, from `k = 2` on, equal to `2n / p²`.

The bounds inside the block kernel are stated for sets in `Type`, so the induction runs there. A
faithful transitive action of a `p`-group on a finite set of `n` points identifies it, after a
numbering of the points, with a transitive `p`-subgroup of `S_n`, with the same normal generation
numbers. This gives both bounds for faithful actions and for permutation groups in all universes.
So the prime-power hypothesis and the ternary hypothesis hold, and the normal generation bound for
transitive nilpotent groups of odd order holds without hypotheses: `d_G(N) ≤ 2n / 9 + ε`, with
`ε = n / 9` if `n = 3` and `N ≠ 1`, and `ε = 0` otherwise. -/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

universe u v

/-- The level bound for transitive `p`-groups of degree `p^k`: `0` at level `0`, `1` at level `1`,
and `2 p^k` at level `k + 2`. -/
private def levelBound (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * p ^ k

/-- For `p ≥ 2`, the level bound at level `k + 1` is at most `p^k`. -/
private theorem levelBound_succ_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : levelBound p (k + 1) ≤ p ^ k := by
  rcases k with _ | k
  · simp [levelBound]
  · calc levelBound p (k + 2) = 2 * p ^ k := rfl
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
      _ = p ^ (k + 1) := by ring

/-- A permutation group on a set with at most one point is trivial, so all its subgroups are. -/
private theorem eq_bot_of_subsingleton {X : Type*} [Subsingleton X] {U : Subgroup (Perm X)}
    (N : Subgroup U) : N = ⊥ :=
  (Subgroup.eq_bot_iff_forall N).mpr fun x _ => Subsingleton.elim x 1

/-- The level bound: a transitive `p`-subgroup `U` of `Sym(X)` with `|X| = p^k` has
`d_U(N) ≤ levelBound p k` for every normal subgroup `N` of `U`. -/
private theorem normalGenerationNumber_le_levelBound {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    ∀ {X : Type} [Finite X] (U : Subgroup (Perm X)) [IsPretransitive U X], IsPGroup p U →
      Nat.card X = p ^ k → ∀ (N : Subgroup U) [N.Normal],
        normalGenerationNumber N ≤ levelBound p k := by
  induction k with
  | zero =>
    intro X _ U _ _ hX N _
    have : Subsingleton X := (Nat.card_eq_one_iff_unique.mp (by rw [hX, pow_zero])).1
    rw [eq_bot_of_subsingleton N, normalGenerationNumber_bot]
    exact le_rfl
  | succ k ih =>
    intro X _ U hU hUp hX N _
    have hp2 : 2 ≤ p := hp.out.two_le
    have hX1 : 1 < Nat.card X := hX ▸ Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt
    -- Cyclic block coordinates of modulus `p` with `p^k` blocks.
    have hJk : Nat.card (Fin (p ^ k)) = p ^ k := Nat.card_fin _
    have hJ : Nat.card (Fin (p ^ k)) = Nat.card X / p := by
      rw [hJk, hX, pow_succ, Nat.mul_div_cancel _ hp.out.pos]
    obtain ⟨C, hCt, hCp⟩ := exists_cyclicBlockCoordinates_of_isPGroup hX1 hU hUp (Fin (p ^ k)) hJ
    have := hCt
    let π := C.blockPerm.rangeRestrict
    have hπ : Function.Surjective π := C.blockPerm.rangeRestrict_surjective
    have hNK : N ⊓ π.ker ≤ C.blockKernel := by
      rw [MonoidHom.ker_rangeRestrict]
      exact inf_le_right
    -- The image term, by induction.
    have : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπ
    have himg : normalGenerationNumber (N.map π) ≤ levelBound p k :=
      ih C.blockPerm.range hCp hJk (N.map π)
    rcases k with _ | k
    · -- One block: the kernel term is at most the number of blocks, `1`.
      have hker : normalGenerationNumber (N ⊓ π.ker) ≤ 1 :=
        (C.normalGen_le_card (N ⊓ π.ker) hNK).trans_eq (by rw [Nat.card_fin, pow_zero])
      exact normalGenerationNumber_le_add_of_le π hπ N hker himg
    · -- At least `p` blocks: a central element of order `p` of `π(U)` fixes no block.
      have hJ1 : 1 < Nat.card (Fin (p ^ (k + 1))) := by
        rw [Nat.card_fin]
        exact Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt
      obtain ⟨z, hz, hzp⟩ := exists_central_orderOf_eq_of_isPGroup hJ1 hCt hCp
      have hz1 : z ≠ 1 := by
        rintro rfl
        rw [orderOf_one] at hzp
        exact hp.out.one_lt.ne hzp
      obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp z.2
      have hord : orderOf (C.blockPerm g) = p := by rw [hg, Subgroup.orderOf_coe, hzp]
      have hfree : ∀ j, C.blockPerm g j ≠ j := by
        rw [hg]
        exact apply_ne_of_mem_center hCt hz hz1
      have hker : normalGenerationNumber (N ⊓ π.ker) ≤ p ^ k :=
        (C.normalGen_le_div_of_free_top (N ⊓ π.ker) hNK g hord hfree).trans_eq
          (by rw [Nat.card_fin, pow_succ, Nat.mul_div_cancel _ hp.out.pos])
      calc normalGenerationNumber N ≤ p ^ k + levelBound p (k + 1) :=
            normalGenerationNumber_le_add_of_le π hπ N hker himg
        _ ≤ p ^ k + p ^ k := Nat.add_le_add_left (levelBound_succ_le hp2 k) _
        _ = levelBound p (k + 2) := by simp only [levelBound]; ring

/-- The first bound in `Type`, multiplied out: a transitive `p`-subgroup `U` of `Sym(X)` has
`d_U(N) · p ≤ |X|` for every normal subgroup `N` of `U`. -/
private theorem normalGenerationNumber_mul_le_card {p : ℕ} [hp : Fact p.Prime] {X : Type}
    [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X] (hU : IsPGroup p U)
    (N : Subgroup U) [N.Normal] : normalGenerationNumber N * p ≤ Nat.card X := by
  -- On at most one point `N` is trivial.
  rcases subsingleton_or_nontrivial X with hX | hX
  · rw [eq_bot_of_subsingleton N, normalGenerationNumber_bot, zero_mul]
    exact Nat.zero_le _
  -- The whole set is one orbit of the `p`-group `U`, so `|X| = p^(k+1)` with `k + 1 ≥ 1`.
  obtain ⟨x⟩ := hX.to_nonempty
  obtain ⟨_ | k, hk⟩ := hU.card_orbit x
  · rw [orbit_eq_univ, Nat.card_univ, pow_zero] at hk
    exact absurd hk Finite.one_lt_card.ne'
  rw [orbit_eq_univ, Nat.card_univ] at hk
  calc normalGenerationNumber N * p ≤ p ^ k * p := Nat.mul_le_mul_right _
        ((normalGenerationNumber_le_levelBound (k + 1) U hU hk N).trans
          (levelBound_succ_le hp.out.two_le k))
    _ = Nat.card X := by rw [hk, pow_succ]

/-- The second bound in `Type`: a transitive `p`-subgroup `U` of `Sym(X)` with `|X| ≠ p` has
`d_U(N) ≤ 2|X| / p²` for every normal subgroup `N` of `U`. -/
private theorem normalGenerationNumber_le_two_mul_card_div_sq_aux {p : ℕ} [hp : Fact p.Prime]
    {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X] (hU : IsPGroup p U)
    (hX : Nat.card X ≠ p) (N : Subgroup U) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card X / p ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rcases isEmpty_or_nonempty X with hX' | hX'
  · rw [eq_bot_of_subsingleton N, normalGenerationNumber_bot, Nat.cast_zero]
    positivity
  -- The whole set is one orbit of the `p`-group `U`, so `|X|` is a power of `p`.
  obtain ⟨x⟩ := hX'
  obtain ⟨k, hk⟩ := hU.card_orbit x
  rw [orbit_eq_univ, Nat.card_univ] at hk
  have hd := normalGenerationNumber_le_levelBound k U hU hk N
  rcases k with _ | _ | k
  · rw [Nat.le_zero.mp hd, Nat.cast_zero]
    positivity
  · exact absurd (hk.trans (pow_one p)) hX
  · calc (normalGenerationNumber N : ℝ) ≤ (2 * p ^ k : ℕ) := by exact_mod_cast hd
      _ = 2 * Nat.card X / p ^ 2 := by
        rw [hk]
        push_cast
        field_simp
        ring

/-- A faithful transitive action of a `p`-group `P` on a finite set `Z` of `n` points identifies
`P`, through a numbering of the points, with a transitive `p`-subgroup `U` of `S_n`, carrying every
normal subgroup `N` of `P` to a normal subgroup of `U` with the same normal generation number. -/
private theorem exists_numberedGroup_normalGenerationNumber_eq {p : ℕ} {P : Type u} {Z : Type v}
    [Group P] [MulAction P Z] [Finite Z] [FaithfulSMul P Z] [IsPretransitive P Z]
    (hP : IsPGroup p P) (N : Subgroup P) [N.Normal] :
    ∃ U : Subgroup (Perm (Fin (Nat.card Z))), IsPretransitive U (Fin (Nat.card Z)) ∧
      IsPGroup p U ∧
        ∃ M : Subgroup U, M.Normal ∧ normalGenerationNumber M = normalGenerationNumber N := by
  let e := Finite.equivFin Z
  let φ := numberedGroupEquiv P e
  exact ⟨numberedGroup P e, inferInstance, hP.of_equiv φ, N.map (φ : P →* numberedGroup P e),
    Subgroup.Normal.map inferInstance _ φ.surjective, normalGenerationNumber_map_equiv φ N⟩

/-- **Normal generation in transitive `p`-groups, faithful actions.** Let `p` be a prime and `P`
a `p`-group acting faithfully and transitively on a finite set `Z`. Every normal subgroup `N` of
`P` has `d_P(N) ≤ ⌊|Z| / p⌋`, the quotient taken in the natural numbers. -/
theorem normalGenerationNumber_le_card_div_of_faithfulSMul {p : ℕ} [hp : Fact p.Prime] {P : Type*}
    {Z : Type*} [Group P] [MulAction P Z] [Finite Z] [FaithfulSMul P Z] [IsPretransitive P Z]
    (hP : IsPGroup p P) (N : Subgroup P) [N.Normal] :
    normalGenerationNumber N ≤ Nat.card Z / p := by
  obtain ⟨U, hU, hUp, M, hM, hMN⟩ := exists_numberedGroup_normalGenerationNumber_eq (Z := Z) hP N
  have := hU
  rw [← hMN, Nat.le_div_iff_mul_le hp.out.pos]
  simpa only [Nat.card_fin] using normalGenerationNumber_mul_le_card hUp M

/-- **Normal generation in transitive `p`-groups, faithful actions, second bound.** Let `p` be a
prime and `P` a `p`-group acting faithfully and transitively on a finite set `Z` with `|Z| ≠ p`.
Every normal subgroup `N` of `P` has `d_P(N) ≤ 2|Z| / p²`, as real numbers. This covers every `Z`
with `|Z| ≥ p²`, and for `p = 3` every `Z` with `|Z| ≠ 3`. -/
theorem normalGenerationNumber_le_two_mul_card_div_sq_of_faithfulSMul {p : ℕ} [Fact p.Prime]
    {P : Type*} {Z : Type*} [Group P] [MulAction P Z] [Finite Z] [FaithfulSMul P Z]
    [IsPretransitive P Z] (hP : IsPGroup p P) (hZ : Nat.card Z ≠ p) (N : Subgroup P) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card Z / p ^ 2 := by
  obtain ⟨U, hU, hUp, M, hM, hMN⟩ := exists_numberedGroup_normalGenerationNumber_eq (Z := Z) hP N
  have := hU
  rw [← hMN]
  simpa only [Nat.card_fin] using
    normalGenerationNumber_le_two_mul_card_div_sq_aux hUp (by rwa [Nat.card_fin]) M

/-- **Normal generation in transitive `p`-groups.** Let `p` be a prime and `U` a transitive
`p`-subgroup of the symmetric group of a finite set `X`. Every normal subgroup `N` of `U` has
`d_U(N) ≤ ⌊|X| / p⌋`, the quotient taken in the natural numbers. -/
theorem normalGenerationNumber_le_card_div_of_isPGroup {p : ℕ} [Fact p.Prime] {X : Type*}
    [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X] (hU : IsPGroup p U)
    (N : Subgroup U) [N.Normal] : normalGenerationNumber N ≤ Nat.card X / p :=
  normalGenerationNumber_le_card_div_of_faithfulSMul hU N

/-- **Normal generation in transitive `p`-groups, second bound.** Let `p` be a prime and `U` a
transitive `p`-subgroup of the symmetric group of a finite set `X` with `|X| ≠ p`. Every normal
subgroup `N` of `U` has `d_U(N) ≤ 2|X| / p²`, as real numbers. This covers every `X` with
`|X| ≥ p²`, and for `p = 3` every `X` with `|X| ≠ 3`. -/
theorem normalGenerationNumber_le_two_mul_card_div_sq_of_isPGroup {p : ℕ} [Fact p.Prime]
    {X : Type*} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X] (hU : IsPGroup p U)
    (hX : Nat.card X ≠ p) (N : Subgroup U) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤ 2 * Nat.card X / p ^ 2 :=
  normalGenerationNumber_le_two_mul_card_div_sq_of_faithfulSMul hU hX N

/-- **Normal generation in transitive subgroups of `S_n` of prime-power order.** Let `p` be a
prime and `U` a transitive subgroup of `S_n = Sym([n])` whose order is a power of `p`. Every
normal subgroup `N` of `U` has `d_U(N) ≤ n / p`, as real numbers. -/
theorem normalGenerationNumber_le_div_of_isPGroup {p : ℕ} [Fact p.Prime] {n : ℕ}
    {U : Subgroup (Perm (Fin n))} [IsPretransitive U (Fin n)] (hU : IsPGroup p U)
    (N : Subgroup U) [N.Normal] : (normalGenerationNumber N : ℝ) ≤ n / p := by
  have h := normalGenerationNumber_le_card_div_of_isPGroup hU N
  rw [Nat.card_fin] at h
  exact (Nat.cast_le.mpr h).trans Nat.cast_div_le

/-- The prime-power hypothesis holds, for `p`-groups in every universe `u` acting on sets in every
universe `v`: a normal subgroup `N` of a `p`-group `P`, `p ≥ 3`, acting faithfully and transitively
on a finite nonempty set `Z` has `d_P(N) ≤ |Z| / p`. -/
theorem primePowerHypothesis : PrimePowerHypothesis.{u, v} := by
  intro p hp _ P _ _ hP Z _ _ _ _ _ N _
  have : Fact p.Prime := ⟨hp⟩
  exact (Nat.cast_le.mpr (normalGenerationNumber_le_card_div_of_faithfulSMul hP N)).trans
    Nat.cast_div_le

/-- The ternary hypothesis holds, for `3`-groups in every universe `u` acting on sets in every
universe `v`: a normal subgroup `N` of a `3`-group `P` acting faithfully and transitively on a
finite nonempty set `Z` with `|Z| ≠ 3` has `d_P(N) ≤ 2|Z| / 9`. -/
theorem ternaryHypothesis : TernaryHypothesis.{u, v} := by
  intro P _ _ hP Z _ _ _ _ _ hZ N _
  have h := normalGenerationNumber_le_two_mul_card_div_sq_of_faithfulSMul hP hZ N
  norm_num at h
  exact h

open scoped Classical in
/-- **Normal generation in transitive nilpotent groups of odd order.** Let `G` be a finite
nilpotent group of odd order acting faithfully and transitively on a nonempty set `Y` of `n`
points, and `N` a normal subgroup of `G`. Then `d_G(N) ≤ 2n / 9 + ε`, as real numbers, where
`ε = n / 9` if `n = 3` and `N ≠ 1`, and `ε = 0` otherwise. -/
theorem normalGenerationNumber_le_two_mul_card_div_nine_add_of_odd {G : Type u} {Y : Type*}
    [Group G] [Finite G] [Group.IsNilpotent G] [MulAction G Y] [Nonempty Y] [FaithfulSMul G Y]
    [IsPretransitive G Y] (hG : Odd (Nat.card G)) (N : Subgroup G) [N.Normal] :
    (normalGenerationNumber N : ℝ) ≤
      2 * Nat.card Y / 9 + if Nat.card Y = 3 ∧ N ≠ ⊥ then (Nat.card Y : ℝ) / 9 else 0 :=
  normalGenerationNumber_le_two_mul_card_div_nine_add primePowerHypothesis ternaryHypothesis hG N

end Erdos1162

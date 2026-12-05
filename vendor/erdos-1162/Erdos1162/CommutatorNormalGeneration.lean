module

public import Erdos1162.BlockKernelNormalGeneration
public import Erdos1162.CyclicBlockCoordinateExistence
public import Mathlib.GroupTheory.Commutator.Basic
import Erdos1162.PrimeTranslationNormalRank
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic

/-!
# The derived quarter bound

Let `U` be a transitive `2`-group of permutations of a finite set `X`, and let `N` be a normal
subgroup of `U` contained in the commutator subgroup `[U, U]`. Then `d_U(N) ≤ ⌊|X| / 4⌋`.

The proof is by induction on `|X|`. For `|X| > 1`, the orbits of a central involution are the
blocks of cyclic block coordinates of modulus `2` indexed by a set `J` of `|X| / 2` blocks, with
block permutation map `π` and block kernel `K`, and `π(U)` is a transitive `2`-group on `J`. The
image `π(N)` lies in `[π(U), π(U)]`.

* If `π(U)` is not elementary abelian, subadditivity along `π` bounds `d_U(N)` by
  `d_U(N ∩ K) + d_{π(U)}(π(N))`. The quarter bound in the block kernel and the induction
  hypothesis bound both terms by `⌊|J| / 4⌋`, and `2 ⌊|J| / 4⌋ ≤ ⌊|X| / 4⌋`.
* If `π(U)` is elementary abelian, it is abelian, so `π(N) = 1` and `N ≤ K`. With one block,
  `U = K` is abelian and `N = 1`. With at least two blocks, a nontrivial element `π(g)` of the
  abelian transitive group `π(U)` is an involution fixing no block, and the half bound gives
  `d_U(N) ≤ ⌊|J| / 2⌋ = ⌊|X| / 4⌋`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- On a set of at most one point, every subgroup of a permutation group is trivial. -/
private theorem eq_bot_of_card_le_one {X : Type*} [Finite X] (hX : Nat.card X ≤ 1)
    {U : Subgroup (Perm X)} (N : Subgroup U) : N = ⊥ := by
  have : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp hX
  rw [Subgroup.eq_bot_iff_forall]
  intro x _
  ext y
  exact Subsingleton.elim _ _

/-- The derived quarter bound for sets of at most `n` points, by induction on `n`. -/
private theorem normalGenerationNumber_le_card_div_four_of_card_le (n : ℕ) :
    ∀ (X : Type) [Finite X], Nat.card X ≤ n → ∀ U : Subgroup (Perm X), IsPretransitive U X →
      IsPGroup 2 U → ∀ (N : Subgroup U) [N.Normal], N ≤ commutator U →
        normalGenerationNumber N ≤ Nat.card X / 4 := by
  induction n with
  | zero =>
    intro X _ hX U _ _ N _ _
    rw [eq_bot_of_card_le_one (hX.trans zero_le_one) N, normalGenerationNumber_bot]
    exact Nat.zero_le _
  | succ n ih =>
    intro X _ hXn U hU hUp N _ hN
    rcases le_or_gt (Nat.card X) 1 with hX1 | hX1
    · rw [eq_bot_of_card_le_one hX1 N, normalGenerationNumber_bot]
      exact Nat.zero_le _
    -- the blocks of a central involution, indexed by a set `J` of `|X| / 2` blocks
    let J := Fin (Nat.card X / 2)
    obtain ⟨C, hJ, hJp⟩ :=
      exists_cyclicBlockCoordinates_of_isPGroup hX1 hU hUp J (by simp [J])
    have : Finite J := C.finite_index
    have hXJ : Nat.card X = 2 * Nat.card J := C.card_eq
    -- the image of `N` lies in the commutator subgroup of `π(U)`
    have hρ := C.blockPerm.rangeRestrict_surjective
    have hNρ : N.map C.blockPerm.rangeRestrict ≤ commutator C.blockPerm.range := by
      rw [← map_commutator_of_surjective hρ]
      exact Subgroup.map_mono hN
    by_cases hsq : ∀ u : U, C.blockPerm u ^ 2 = 1
    · -- `π(U)` is elementary abelian, hence abelian, so `π(N) = 1` and `N ≤ K`
      have hdvd (σ : C.blockPerm.range) : orderOf σ ∣ 2 := by
        obtain ⟨_, u, rfl⟩ := σ
        rw [← Subgroup.orderOf_coe]
        exact orderOf_dvd_of_pow_eq_one (hsq u)
      have hcomm (u v : U) : C.blockPerm u * C.blockPerm v = C.blockPerm v * C.blockPerm u :=
        congrArg Subtype.val (Commute.of_orderOf_dvd_two hdvd ⟨_, u, rfl⟩ ⟨_, v, rfl⟩).eq
      have hbot : commutator C.blockPerm.range = ⊥ := by
        rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
        rintro ⟨_, u, rfl⟩ -
        rw [Subgroup.mem_centralizer_iff]
        rintro ⟨_, v, rfl⟩ -
        exact Subtype.ext (hcomm v u)
      have hNK : N ≤ C.blockKernel := by
        intro x hx
        have h1 := hNρ (Subgroup.mem_map_of_mem C.blockPerm.rangeRestrict hx)
        rw [hbot, Subgroup.mem_bot] at h1
        change x ∈ C.blockPerm.ker
        rw [← MonoidHom.ker_rangeRestrict]
        exact MonoidHom.mem_ker.mpr h1
      rcases le_or_gt (Nat.card J) 1 with hJ1 | hJ1
      · -- with one block, `U = K` is abelian, so `N ≤ [U, U] = 1`
        have : Subsingleton J := Finite.card_le_one_iff_subsingleton.mp hJ1
        have hUK (u : U) : u ∈ C.blockKernel :=
          C.mem_blockKernel.mpr fun _ => Subsingleton.elim _ _
        have hU1 : commutator U = ⊥ := by
          rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
          intro u _
          rw [Subgroup.mem_centralizer_iff]
          intro v _
          exact congrArg Subtype.val
            (C.blockKernel_isMulCommutative.is_comm.comm ⟨v, hUK v⟩ ⟨u, hUK u⟩)
        rw [le_bot_iff.mp (hN.trans hU1.le), normalGenerationNumber_bot]
        exact Nat.zero_le _
      -- with at least two blocks, a nontrivial `π(g)` is an involution fixing no block
      have : Nontrivial J := Finite.one_lt_card_iff_nontrivial.mp hJ1
      obtain ⟨i, j, hij⟩ := exists_pair_ne J
      obtain ⟨⟨σ, hσ⟩, hσij⟩ := hJ.exists_smul_eq i j
      obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hσ
      have hg1 : C.blockPerm g ≠ 1 := by
        intro h
        apply hij
        have hgij : C.blockPerm g i = j := hσij
        rwa [h, Perm.one_apply] at hgij
      have hfree (k : J) : C.blockPerm g k ≠ k := by
        intro hk
        refine hg1 (eq_one_of_mem_centralizer_of_apply_eq hJ ?_ hk)
        rw [Subgroup.mem_centralizer_iff]
        intro τ hτ
        obtain ⟨v, rfl⟩ := MonoidHom.mem_range.mp hτ
        exact hcomm v g
      calc normalGenerationNumber N ≤ Nat.card J / 2 :=
            C.normalGen_le_div_of_free_top N hNK g (orderOf_eq_prime (hsq g) hg1) hfree
        _ = Nat.card X / 4 := by omega
    · -- subadditivity along `π`, with the quarter bound on `N ∩ K` and induction on `π(N)`
      have hK : normalGenerationNumber (N ⊓ C.blockPerm.rangeRestrict.ker) ≤ Nat.card J / 4 := by
        rw [MonoidHom.ker_rangeRestrict]
        exact C.normalGenerationNumber_le_card_div_four hUp hJ hsq inf_le_right
      have : (N.map C.blockPerm.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ hρ
      have hQ : normalGenerationNumber (N.map C.blockPerm.rangeRestrict) ≤ Nat.card J / 4 :=
        ih J (by omega) C.blockPerm.range hJ hJp _ hNρ
      have := normalGenerationNumber_le_add_of_le _ hρ N hK hQ
      omega

/-- **The derived quarter bound.** Let `X` be a finite set, let `U` be a transitive `2`-group of
permutations of `X`, and let `N` be a normal subgroup of `U` contained in the commutator subgroup
`[U, U]`. Then `d_U(N) ≤ ⌊|X| / 4⌋`. -/
theorem normalGenerationNumber_le_card_div_four_of_le_commutator {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (hU : IsPretransitive U X) (hUp : IsPGroup 2 U) {N : Subgroup U}
    [N.Normal] (hN : N ≤ commutator U) : normalGenerationNumber N ≤ Nat.card X / 4 :=
  normalGenerationNumber_le_card_div_four_of_card_le (Nat.card X) X le_rfl U hU hUp N hN

end Erdos1162

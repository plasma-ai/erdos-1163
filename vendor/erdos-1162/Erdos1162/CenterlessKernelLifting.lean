module

public import Erdos1162.CenterlessProductQuotientMaps
public import Erdos1162.OrbitKernelComparison

/-!
# Lifting quotient maps through a kernel with centreless simple factors

Let `J ≤ S_b` and let `π : U → Q` be a surjective homomorphism of finite groups whose kernel is
isomorphic to a product of finitely many finite simple centreless groups `T i`, with
`|Aut(T i)| ≤ A`. Then
`|Z_J(U)| ≤ ν(ker π) (1 + b (b + 1) A) ^ |I| |ker π| ^ rk(Q) |Z_J(Q)|`.

A permutation of `b` points is determined by its permutation matrix, a `b × b` matrix of bits, so
every subgroup `F ≤ J` has `|F| ≤ 2 ^ (b b)` and `⌊log₂ |F|⌋ ≤ b (b + 1)`. The count of quotient
maps onto a product of centreless simple groups then bounds `|Z_F(ker π)|` by
`ν(ker π) (1 + b (b + 1) A) ^ |I|`. The comparison for lifting quotient maps through a kernel,
`orbitQuotientMap_le_kernel_mul`, then gives the bound. That comparison takes `U` and `Q` in
`Type`.
-/

@[expose] public section

open Function

namespace Erdos1162

/-- A subgroup `F` of `S_b` has `⌊log₂ |F|⌋ ≤ b (b + 1)`: a permutation is determined by its
permutation matrix, a `b × b` matrix of bits, so `|F| ≤ 2 ^ (b b) < 2 ^ (b (b + 1) + 1)`. -/
private theorem log_card_subgroup_perm_le {b : ℕ} (F : Subgroup (Equiv.Perm (Fin b))) :
    Nat.log 2 (Nat.card F) ≤ b * (b + 1) := by
  -- The permutation matrix of `σ` has the bit `true` at `(i, j)` exactly when `σ i = j`.
  let matrix (σ : F) (p : Fin b × Fin b) : Bool := decide ((σ : Equiv.Perm (Fin b)) p.1 = p.2)
  have hmatrix : Injective matrix := by
    intro σ τ h
    refine Subtype.ext (Equiv.ext fun i => ?_)
    have hi : (τ : Equiv.Perm (Fin b)) i = (σ : Equiv.Perm (Fin b)) i := by
      simpa [matrix] using congrFun h (i, (σ : Equiv.Perm (Fin b)) i)
    exact hi.symm
  have hF : Nat.card F < 2 ^ (b * (b + 1) + 1) :=
    calc
      Nat.card F ≤ Nat.card (Fin b × Fin b → Bool) := Nat.card_le_card_of_injective matrix hmatrix
      _ = 2 ^ (b * b) := by
        rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
          Fintype.card_bool]
      _ < 2 ^ (b * (b + 1) + 1) :=
        Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_of_le (Nat.mul_le_mul_left b (Nat.le_succ b)))
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow Nat.card_pos.ne' hF)

/-- Let `J ≤ S_b`, let `π : U → Q` be a surjective homomorphism of finite groups in `Type`, and let
`e : ker π ≃* ∏ i, T i` be an isomorphism onto the product of finitely many finite simple
centreless groups with `|Aut(T i)| ≤ A` for every `i`. Then
`|Z_J(U)| ≤ ν(ker π) (1 + b (b + 1) A) ^ |I| |ker π| ^ rk(Q) |Z_J(Q)|`, where `ν(ker π)` is the
number of normal subgroups of `ker π`. -/
theorem card_orbitQuotientMap_le_of_ker_mulEquiv_pi {b : ℕ} (J : Subgroup (Equiv.Perm (Fin b)))
    {U Q : Type} {I : Type*} [Group U] [Group Q] [Finite U] [Finite Q] [Finite I] {T : I → Type*}
    [∀ i, Group (T i)] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    {π : U →* Q} (hπ : Surjective π) (e : π.ker ≃* ∀ i, T i) {A : ℕ}
    (hA : ∀ i, Nat.card (MulAut (T i)) ≤ A) :
    Nat.card (OrbitQuotientMap J U) ≤
      Nat.card {N : Subgroup π.ker // N.Normal} * (1 + b * (b + 1) * A) ^ Nat.card I *
        Nat.card π.ker ^ Group.rank Q * Nat.card (OrbitQuotientMap J Q) :=
  orbitQuotientMap_le_kernel_mul J π hπ _ fun F _ =>
    card_orbitQuotientMap_le_of_mulEquiv_pi e hA (log_card_subgroup_perm_le F)

end Erdos1162

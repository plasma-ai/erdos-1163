module

public import Erdos1162.BoundedWreathRankReduction
public import Erdos1162.CommutativeKernelRank

/-!
# Rank increments from normal generation of commutative wreath kernels

`BoundedCommutativeWreathNormalGeneration` asserts that for every bound `B` and every `ε > 0`, once
`s` is large, an embedding into `D ≀ Q` that maps onto `Q` and is surjective on block stabilizers,
with `|D| ≤ B` and `Q` transitive of degree `s`, has at each commutative minimal normal subgroup of
`D` a compression kernel with normal generation number at most `εs`.
`bounded_commutative_wreath_rank_increment_of_normal_generation` shows that this gives
`BoundedCommutativeWreathRankIncrement`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction

namespace Erdos1162

open WreathProduct

/-- The normal-generator estimate on the actual commutative compression
kernels is enough to handle the commutative layers. -/
@[expose] def BoundedCommutativeWreathNormalGeneration : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
    ∀ (A D : Type) [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) →
      Nat.card D ≤ B → ∀ ρ : A →* WreathProduct D Q (Fin s),
      Function.Injective ρ → Function.Surjective (rightHom.comp ρ) → WreathProduct.SurjectiveOnBlockStabilizers ρ →
      ∀ (N : Subgroup D) [N.Normal], N ≠ ⊥ →
        (∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → IsMulCommutative N →
        (normalGenerationNumber ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker:ℝ) ≤ ε*s

theorem bounded_commutative_wreath_rank_increment_of_normal_generation
    (h : BoundedCommutativeWreathNormalGeneration) : BoundedCommutativeWreathRankIncrement := by
  intro B ε hε
  filter_upwards [h B ε hε] with s hs
  intro A D _ _ _ _ Q ht hB ρ hρ hTop hFull N _ hN hMin hAbelian
  let φ := QuotientGroup.mk' N
  let f := (WreathProduct.map φ).comp ρ
  let : IsMulCommutative φ.ker := by
    rw [show φ.ker = N from QuotientGroup.ker_mk' N]
    exact hAbelian
  let : IsMulCommutative ((WreathProduct.map φ).comp ρ).ker := ⟨⟨fun a b => by
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    change WreathProduct.kernelCoordinate ρ φ i (a*b) =
      WreathProduct.kernelCoordinate ρ φ i (b*a)
    rw [map_mul,map_mul]
    exact IsMulCommutative.is_comm.comm _ _⟩⟩
  have hr : (Group.rank A:ℝ) ≤ (Group.rank f.range:ℝ) + (normalGenerationNumber f.ker:ℝ) := by
    exact_mod_cast (rank_le_normalGen_ker_add_rank_range f).trans_eq (Nat.add_comm _ _)
  exact hr.trans (add_le_add le_rfl (hs A D Q ht hB ρ hρ hTop hFull N hN hMin hAbelian))

/-- info: 'Erdos1162.bounded_commutative_wreath_rank_increment_of_normal_generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_commutative_wreath_rank_increment_of_normal_generation

end Erdos1162

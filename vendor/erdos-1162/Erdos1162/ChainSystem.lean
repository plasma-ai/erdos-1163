module

public import Erdos1162.TableauCount
public import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Fin

/-! Chain systems and their tableau families.

A chain system for groups `F i`, `i < t`, is a family of increasing sequences
`C_i(0) ≤ ⋯ ≤ C_i(t - 1)` of subgroups of `F i`. For a permutation `σ` of `Fin t`, placing the
factor `F (σ k)` at position `k` gives the tableau family `𝓕(σ, C)` of the product
`∏ k, F (σ k)`: its prescribed tableau has the entry `C_{σ j}(k)` in row `k` and column `j`.
A group of order `n` has at most `2^n` subgroups, and an increasing sequence of length `t` in a
finite partial order `Q` is determined by the numbers of its terms below each element of `Q`.
So there are at most `t! (t + 1)^(2^K t)` pairs of a permutation and a chain system when every
`F i` has order at most `K`. -/

@[expose] public section

namespace Erdos1162

open Subgroup

variable {t : ℕ} (F : Fin t → Type*) [∀ i, Group (F i)]

/-- A chain system for the groups `F i`, `i < t`: for every `i` an increasing sequence
`C_i(0) ≤ C_i(1) ≤ ⋯ ≤ C_i(t - 1)` of subgroups of `F i`, with as many terms as factors. -/
structure ChainSystem where
  /-- The chain `C_i` of the factor `i`; its term at `j` is `C_i(j) = chain i j`. -/
  chain : (i : Fin t) → Fin t → Subgroup (F i)
  /-- Each chain `C_i` is increasing. -/
  monotone_chain : ∀ i, Monotone (chain i)

namespace ChainSystem

variable {F}

/-- Two chain systems are equal when all their terms are equal. -/
@[ext]
theorem ext {C D : ChainSystem F} (h : ∀ i j, C.chain i j = D.chain i j) : C = D := by
  obtain ⟨c, hc⟩ := C
  obtain ⟨d, hd⟩ := D
  congr
  exact funext fun i => funext fun j => h i j

/-- There are finitely many chain systems of finite groups. -/
instance instFinite [∀ i, Finite (F i)] : Finite (ChainSystem F) :=
  Finite.of_injective (fun C : ChainSystem F => C.chain) fun _ _ h =>
    ext fun i j => congrFun (congrFun h i) j

/-- The chain systems of finite groups, enumerated by choice. -/
noncomputable instance instFintype [∀ i, Finite (F i)] : Fintype (ChainSystem F) :=
  Fintype.ofFinite _

/-- The tableau family `𝓕(σ, C)` of a permutation `σ` of `Fin t` and a chain system `C`: the
family `𝓕(L, R)` for the product `∏ k, F (σ k)` with leading images `L k = C_{σ k}(k)` and
tableau entries `R k j = C_{σ j}(k)`. -/
def tableauFamily (C : ChainSystem F) (σ : Equiv.Perm (Fin t)) :
    Set (Subgroup (∀ k, F (σ k))) :=
  Erdos1162.tableauFamily (fun k => C.chain (σ k) k) fun k j => C.chain (σ j) k

/-- A subgroup `S` of `∏ k, F (σ k)` lies in `𝓕(σ, C)` exactly when it is subdirect and
nilpotent with leading images `L_k(S) = C_{σ k}(k)` and tableau entries
`T_{k,j}(S) = C_{σ j}(k)`. -/
theorem mem_tableauFamily {C : ChainSystem F} {σ : Equiv.Perm (Fin t)}
    {S : Subgroup (∀ k, F (σ k))} :
    S ∈ C.tableauFamily σ ↔ IsSubdirect S ∧ Group.IsNilpotent S ∧
      (∀ k, leadingImage S k = C.chain (σ k) k) ∧ ∀ k j, tableauEntry S k j = C.chain (σ j) k :=
  Erdos1162.mem_tableauFamily

end ChainSystem

/-- A group of order `n` has at most `2^n` subgroups. -/
theorem card_subgroup_le_two_pow_card (G : Type*) [Group G] [Finite G] :
    Nat.card (Subgroup G) ≤ 2 ^ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  calc Nat.card (Subgroup G) ≤ Nat.card (Set G) :=
        Nat.card_le_card_of_injective _ SetLike.coe_injective
    _ = 2 ^ Nat.card G := by
        rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

/-- Two increasing sequences `f g : Fin t → Q` with the same number of terms below every element
of `Q` are equal. -/
private theorem eq_of_card_filter_le_eq {Q : Type*} [PartialOrder Q] [DecidableLE Q] {t : ℕ}
    {f g : Fin t → Q} (hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x, (Finset.univ.filter fun i => f i ≤ x).card =
      (Finset.univ.filter fun i => g i ≤ x).card) :
    f = g := by
  -- If `f` and `g` have the same counts, then `f j ≤ x` implies `g j ≤ x`.
  have key : ∀ f g : Fin t → Q, Monotone f → Monotone g →
      (∀ x, (Finset.univ.filter fun i => f i ≤ x).card =
        (Finset.univ.filter fun i => g i ≤ x).card) →
      ∀ j x, f j ≤ x → g j ≤ x := by
    intro f g hf hg hfg j x hfx
    by_contra hgx
    have hg' : (Finset.univ.filter fun i => g i ≤ x) ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      by_contra hij
      exact hgx ((hg (not_lt.mp hij)).trans hi.2)
    have hf' : Finset.Iic j ⊆ (Finset.univ.filter fun i => f i ≤ x) := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hf hi).trans hfx⟩
    have h₁ := Finset.card_le_card hg'
    have h₂ := Finset.card_le_card hf'
    rw [Fin.card_Iio] at h₁
    rw [Fin.card_Iic] at h₂
    have := hfg x
    omega
  exact funext fun j => le_antisymm (key g f hg hf (fun x => (hfg x).symm) j (g j) le_rfl)
    (key f g hf hg hfg j (f j) le_rfl)

/-- An increasing sequence `f : Fin t → Q` in a finite partial order is determined by the
numbers of its terms below each element of `Q`, so there are at most `(t + 1)^|Q|` of them. -/
theorem card_monotone_le (Q : Type*) [PartialOrder Q] [Finite Q] (t : ℕ) :
    Nat.card {f : Fin t → Q // Monotone f} ≤ (t + 1) ^ Nat.card Q := by
  classical
  let φ : {f : Fin t → Q // Monotone f} → Q → Fin (t + 1) := fun f x =>
    ⟨(Finset.univ.filter fun i => f.1 i ≤ x).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin t).le)⟩
  have hφ : Function.Injective φ := fun f g h =>
    Subtype.ext (eq_of_card_filter_le_eq f.2 g.2 fun x => congrArg Fin.val (congrFun h x))
  calc Nat.card {f : Fin t → Q // Monotone f} ≤ Nat.card (Q → Fin (t + 1)) :=
        Nat.card_le_card_of_injective φ hφ
    _ = (t + 1) ^ Nat.card Q := by rw [Nat.card_fun, Nat.card_fin]

/-- If every `F i` has order at most `K`, there are at most `(t + 1)^(2^K t)` chain systems. -/
theorem card_chainSystem_le [∀ i, Finite (F i)] {K : ℕ} (hK : ∀ i, Nat.card (F i) ≤ K) :
    Nat.card (ChainSystem F) ≤ (t + 1) ^ (2 ^ K * t) := by
  classical
  -- Record, for every factor `i` and subgroup `x ≤ F i`, the number of terms of `C_i` below
  -- `x`. This is one function on the disjoint union of the subgroup lattices of the `F i`.
  let φ : ChainSystem F → (Σ i, Subgroup (F i)) → Fin (t + 1) := fun C p =>
    ⟨(Finset.univ.filter fun j => C.chain p.1 j ≤ p.2).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_fin t).le)⟩
  have hφ : Function.Injective φ := fun C D h => ChainSystem.ext fun i => congrFun
    (eq_of_card_filter_le_eq (C.monotone_chain i) (D.monotone_chain i) fun x =>
      congrArg Fin.val (congrFun h ⟨i, x⟩))
  -- The disjoint union of the subgroup lattices has at most `2^K t` elements.
  have hsum : Nat.card (Σ i, Subgroup (F i)) ≤ 2 ^ K * t := by
    rw [Nat.card_sigma]
    calc ∑ i, Nat.card (Subgroup (F i)) ≤ ∑ _i : Fin t, 2 ^ K :=
          Finset.sum_le_sum fun i _ => (card_subgroup_le_two_pow_card (F i)).trans
            (Nat.pow_le_pow_right two_pos (hK i))
      _ = 2 ^ K * t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  calc Nat.card (ChainSystem F) ≤ Nat.card ((Σ i, Subgroup (F i)) → Fin (t + 1)) :=
        Nat.card_le_card_of_injective φ hφ
    _ = (t + 1) ^ Nat.card (Σ i, Subgroup (F i)) := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (t + 1) ^ (2 ^ K * t) := Nat.pow_le_pow_right t.succ_pos hsum

/-- If every `F i` has order at most `K`, there are at most `t! (t + 1)^(2^K t)` pairs of a
permutation of `Fin t` and a chain system. -/
theorem card_perm_prod_chainSystem_le [∀ i, Finite (F i)] {K : ℕ}
    (hK : ∀ i, Nat.card (F i) ≤ K) :
    Nat.card (Equiv.Perm (Fin t) × ChainSystem F) ≤ t.factorial * (t + 1) ^ (2 ^ K * t) := by
  rw [Nat.card_prod, Nat.card_perm, Nat.card_fin]
  exact Nat.mul_le_mul_left _ (card_chainSystem_le F hK)

end Erdos1162

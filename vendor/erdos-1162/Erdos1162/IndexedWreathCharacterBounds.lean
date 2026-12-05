module

public import Erdos1162.ElementaryCompressionDualCapacity
public import Erdos1162.ElementaryWreathPrimeComparison
public import Erdos1162.VectorWreathCycleCapacity
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exterior character bounds for wreath compression kernels

Let `ρ : A → D ≀ Q` be injective with block index set `I`, and let `φ : D → D'` have commutative
kernel of order at most `p^d` killed by the prime `p`. With `M` bounding `ZMod p` character counts
at index at most `|A|` in the exterior, `elementary_indexed_wreath_compression_maps_le` compares
orbit quotient maps to `A` with those to the compressed image at cost `C·M^{d|I|}`. For `p = 2`, if
some block permutation from `A` has at most `|I|/2` cycles,
`binary_cycle_wreath_compression_maps_le` gives an exponent `t` with `2t ≤ d|I|`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

private theorem wreath_compression_maps_le_of_separation {A D D' Q I : Type}
    [Group A] [Finite A] [Group D] [Group D'] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (φ : D →* D') [IsMulCommutative φ.ker] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ x : φ.ker, x^p = 1) (t : ℕ)
    (hsep : OrbitFibre.SeparatesKernelQuotients ((WreathProduct.map φ).comp ρ).rangeRestrict
      (Multiplicative (ZMod p)) t) :
    ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M) →
        Nat.card (OrbitQuotientMap J A) ≤
          C*M^t*Nat.card (OrbitQuotientMap J ((WreathProduct.map φ).comp ρ).range) := by
  let π := ((WreathProduct.map φ).comp ρ).rangeRestrict
  let : Finite ((WreathProduct.map φ).comp ρ).range := Finite.of_surjective π ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
  have hker : π.ker = ((WreathProduct.map φ).comp ρ).ker := MonoidHom.ker_rangeRestrict _
  obtain ⟨hcomm,_⟩ := elementary_compression_kernel_properties ρ φ hρ hpow
  let : IsMulCommutative π.ker := by rw [hker]; exact hcomm
  have hcard := Nat.card_le_card_of_surjective π ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
  let C := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank ((WreathProduct.map φ).comp ρ).range
  refine ⟨C,fun b J M hM => ?_⟩
  exact quotient_maps_le_of_exterior_character_bound π ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
    J hsep (fun T => by
      obtain ⟨hle,hi⟩ := exteriorKernel_index_le T
      exact hM _ hle (hi.trans hcard))

/-- A cycle cover with at most half as many seeds as blocks bounds exterior
character tests for the actual binary compression kernel. -/
theorem binary_cycle_wreath_compression_maps_le {A D D' Q I : Type}
    [Group A] [Finite A] [Group D] [Finite D] [Group D'] [Group Q]
    [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (φ : D →* D') [IsMulCommutative φ.ker] (hpow : ∀ x : φ.ker, x^2 = 1)
    (d : ℕ) (hcard : Nat.card φ.ker ≤ 2^d) (g : A) {r : ℕ}
    (seeds : Fin r → I) (hr : 2*r ≤ Nat.card I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    ∃ C t : ℕ, 2*t ≤ d*Nat.card I ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M) →
        Nat.card (OrbitQuotientMap J A) ≤
          C*M^t*Nat.card (OrbitQuotientMap J ((WreathProduct.map φ).comp ρ).range) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module (ZMod 2) (Additive φ.ker) := zmodModule hpow
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod 2) (Additive φ.ker) := Module.Finite.of_finite
  have hsize : Nat.card φ.ker = 2^Module.finrank (ZMod 2) (Additive φ.ker) := by
    rw [← Nat.card_congr (α := Additive φ.ker) Additive.toMul,
      Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  have hdim : Module.finrank (ZMod 2) (Additive φ.ker) ≤ d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hsize ▸ hcard)
  let t := r*Module.finrank (ZMod 2) (Additive φ.ker)
  let K := ((WreathProduct.map φ).comp ρ).ker
  obtain ⟨hcomm,hpowK⟩ := elementary_compression_kernel_properties ρ φ hρ hpow
  let : IsMulCommutative K := hcomm
  have hgenK := elementary_compression_dual_uniform_of_cycle_cover ρ hρ φ hpow hpowK g seeds hcover
  let π := ((WreathProduct.map φ).comp ρ).rangeRestrict
  have hker : π.ker = K := MonoidHom.ker_rangeRestrict _
  have uniform {T : Subgroup A} [T.Normal] (he : T = K) [IsMulCommutative T]
      (hpowT : ∀ x : T, x^2 = 1) :
      let := zmodModule hpowT
      SubrepresentationsGeneratedByAtMost (conjRepresentation T 2).dual t := by
    subst T
    exact hgenK
  let : IsMulCommutative π.ker := by rw [hker]; exact hcomm
  have hpowπ : ∀ x : π.ker, x^2 = 1 := by rw [hker]; exact hpowK
  have hsep := conjRepresentation_separates_kernel_quotients π 2 hpowπ (uniform hker hpowπ)
  obtain ⟨C,hC⟩ := wreath_compression_maps_le_of_separation ρ hρ φ hpow t hsep
  have ht : 2*t ≤ d*Nat.card I := by
    dsimp only [t]
    rw [← Nat.mul_assoc, Nat.mul_comm d]
    exact Nat.mul_le_mul hr hdim
  exact ⟨C,t,ht,hC⟩

/-- An elementary local kernel of order at most `p^d` uses at most `d`
character tests per original block, with any uniform exterior cap. -/
theorem elementary_indexed_wreath_compression_maps_le {A D D' Q I : Type}
    [Group A] [Finite A] [Group D] [Finite D] [Group D'] [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (φ : D →* D') [IsMulCommutative φ.ker] (p : ℕ) [Fact p.Prime]
    (hpow : ∀ x : φ.ker, x^p = 1) (d : ℕ) (hcard : Nat.card φ.ker ≤ p^d) :
    ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))) (M : ℕ),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card A →
        Nat.card (F →* Multiplicative (ZMod p)) ≤ M) →
        Nat.card (OrbitQuotientMap J A) ≤
          C*M^(d*Nat.card I)*Nat.card (OrbitQuotientMap J ((WreathProduct.map φ).comp ρ).range) := by
  let π := ((WreathProduct.map φ).comp ρ).rangeRestrict
  have hker : π.ker = ((WreathProduct.map φ).comp ρ).ker := MonoidHom.ker_rangeRestrict _
  obtain ⟨hcomm,hpowK⟩ := elementary_compression_kernel_properties ρ φ hρ hpow
  let : IsMulCommutative π.ker := by rw [hker]; exact hcomm
  have hpowπ : ∀ x : π.ker, x^p = 1 := by rw [hker]; exact hpowK
  let : Module (ZMod p) (Additive π.ker) := zmodModule hpowπ
  let : Finite (Additive π.ker) := inferInstanceAs (Finite π.ker)
  let : Module.Finite (ZMod p) (Additive π.ker) := Module.Finite.of_finite
  have hc : Nat.card π.ker ≤ p^(d*Nat.card I) := by
    rw [hker]
    have h := Nat.card_le_card_of_injective (fun k i => WreathProduct.kernelCoordinate ρ φ i k)
      (WreathProduct.pi_kernelCoordinate_injective hρ φ)
    rw [Nat.card_fun] at h
    exact h.trans ((Nat.pow_le_pow_left hcard _).trans_eq (pow_mul p d (Nat.card I)).symm)
  have hsize : Nat.card π.ker = p^Module.finrank (ZMod p) (Additive π.ker) := by
    rw [← Nat.card_congr (α := Additive π.ker) Additive.toMul,
      Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  have hdim : Module.finrank (ZMod p) (Additive π.ker) ≤ d*Nat.card I :=
    (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp (hsize ▸ hc)
  have hgen : SubrepresentationsGeneratedByAtMost (conjRepresentation π.ker p).dual
      (d*Nat.card I) := SubrepresentationsGeneratedByAtMost.of_finrank_le _ (by rwa [Subspace.dual_finrank_eq])
  have hsep := conjRepresentation_separates_kernel_quotients π p hpowπ hgen
  exact wreath_compression_maps_le_of_separation ρ hρ φ hpow _ hsep

end Erdos1162

/-- info: 'Erdos1162.binary_cycle_wreath_compression_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.binary_cycle_wreath_compression_maps_le

/-- info: 'Erdos1162.elementary_indexed_wreath_compression_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.elementary_indexed_wreath_compression_maps_le

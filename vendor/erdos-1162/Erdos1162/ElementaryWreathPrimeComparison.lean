module

public import Erdos1162.ElementaryCompressionKernel
public import Erdos1162.ElementaryConjugationDualCount
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.PrimeCharacterBound
import Mathlib.FieldTheory.Finiteness

/-!
# Prime comparison through elementary wreath kernels

Every subrepresentation of a representation of dimension at most `t` needs at most `t` generators.
For a surjection `U → Q` with elementary abelian `p`-kernel of order at most `p^t`, some `C` gives
`|OrbitQuotientMap J U| ≤ C p^(⌊b/p⌋ t) |OrbitQuotientMap J Q|` for all `J ≤ S_b`
(`elementary_prime_quotient_maps_le`). For an injective `A → W(D,Q,I)` and `φ : D → D′` with
elementary abelian `p`-kernel of order at most `p^d`, the comparison for `A` against its quotient by
the compression kernel has exponent `⌊b/p⌋ d |I|` (`elementary_wreath_prime_comparison`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped IsMulCommutative MonoidAlgebra

namespace Erdos1162

open WreathProduct

/-- A representation on a space of dimension at most `t` is uniformly generated
by `t` vectors: a basis of a subrepresentation, padded with zero vectors, spans it. -/
theorem SubrepresentationsGeneratedByAtMost.of_finrank_le {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) {t : ℕ}
    (h : Module.finrank k V ≤ t) : SubrepresentationsGeneratedByAtMost ρ t := by
  intro W
  let b := Module.finBasis k W.toSubmodule
  have hW : Module.finrank k W.toSubmodule ≤ t := (Submodule.finrank_le _).trans h
  refine GeneratedByAtMost.iff_forall_subrepresentation.mpr
    ⟨fun j => if hj : (j : ℕ) < Module.finrank k W.toSubmodule then b ⟨j,hj⟩ else 0,
      fun W' hW' v => ?_⟩
  have hspan : Submodule.span k (Set.range b) ≤ W'.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    have hj := hW' ⟨j,j.isLt.trans_le hW⟩
    beta_reduce at hj
    rwa [dite_eq_left j.isLt] at hj
  rw [b.span_eq] at hspan
  exact hspan Submodule.mem_top

/-- An elementary kernel of order at most `p^t` needs at most `t` character
tests. Each exterior test has at most `p^(b/p)` choices. -/
theorem elementary_prime_quotient_maps_le {U Q : Type} [Group U] [Finite U] [Group Q] [Finite Q]
    (π : U →* Q) (hπ : Function.Surjective π) [IsMulCommutative π.ker]
    (p : ℕ) [Fact p.Prime] (hpow : ∀ k : π.ker, k^p = 1) (t : ℕ)
    (hcard : Nat.card π.ker ≤ p^t) :
    ∃ D : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*p^((b/p)*t)*Nat.card (OrbitQuotientMap J Q) := by
  let := zmodModule hpow
  let : Finite (Additive π.ker) := inferInstanceAs (Finite π.ker)
  let : Module.Finite (ZMod p) (Additive π.ker) := Module.Finite.of_finite
  have hp : p.Prime := Fact.out
  have hsize : Nat.card π.ker = p ^ Module.finrank (ZMod p) (Additive π.ker) := by
    rw [← Nat.card_congr (α := Additive π.ker) Additive.toMul,
      Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  have hdim : Module.finrank (ZMod p) (Additive π.ker) ≤ t := by
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    rw [← hsize]
    exact hcard
  have hgen : SubrepresentationsGeneratedByAtMost (conjRepresentation π.ker p).dual t :=
    SubrepresentationsGeneratedByAtMost.of_finrank_le _ (by rwa [Subspace.dual_finrank_eq])
  have hsep := conjRepresentation_separates_kernel_quotients π p hpow hgen
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank Q
  refine ⟨D,fun b J => ?_⟩
  have hchar (T : OrbitFibre J Q) := permutation_prime_character_card_le hp T.exteriorKernel
  have h := quotient_maps_le_of_exterior_character_bound π hπ J hsep hchar
  simpa only [D,pow_mul] using h

/-- Compress the actual wreath image through an elementary local kernel.
The kernel has at most one local dimension allowance per original block. -/
theorem elementary_wreath_prime_comparison {A D D' Q I : Type}
    [Group A] [Finite A] [Group D] [Finite D] [Group D'] [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (φ : D →* D') [IsMulCommutative φ.ker] (p : ℕ) [Fact p.Prime]
    (hpow : ∀ k : φ.ker, k^p = 1) (d : ℕ) (hcard : Nat.card φ.ker ≤ p^d) :
    ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J A) ≤
        C*p^((b/p)*(d*Nat.card I))*
          Nat.card (OrbitQuotientMap J (A ⧸ ((WreathProduct.map φ).comp ρ).ker)) := by
  let K := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' K
  have hπ : π.ker = K := QuotientGroup.ker_mk' K
  obtain ⟨hComm,hPower⟩ := elementary_compression_kernel_properties ρ φ hρ hpow
  let : IsMulCommutative π.ker := by rw [hπ]; exact hComm
  have hpow' : ∀ k : π.ker, k^p=1 := by rw [hπ]; exact hPower
  have hcard' : Nat.card π.ker ≤ p^(d*Nat.card I) := by
    rw [hπ]
    have h := Nat.card_le_card_of_injective (fun k i => WreathProduct.kernelCoordinate ρ φ i k)
      (WreathProduct.pi_kernelCoordinate_injective hρ φ)
    rw [Nat.card_fun] at h
    exact h.trans ((Nat.pow_le_pow_left hcard _).trans_eq (pow_mul p d (Nat.card I)).symm)
  exact elementary_prime_quotient_maps_le π (QuotientGroup.mk'_surjective K) p hpow' _ hcard'

end Erdos1162

/-- info: 'Erdos1162.elementary_wreath_prime_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.elementary_wreath_prime_comparison

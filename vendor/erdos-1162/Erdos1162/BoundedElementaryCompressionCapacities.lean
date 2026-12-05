module

public import Erdos1162.ElementaryCompressionInducedRank
public import Erdos1162.ElementaryCompressionDualCapacity

/-!
# Capacities of bounded elementary compression kernels

Assume `BoundedInducedUniformGeneration` for bounded-dimensional inducing modules over bounded prime
fields. For fixed `B`, every `ε > 0` and all large `s`, consider an embedding into `D ≀ Q`
surjecting onto the transitive degree-`s` top with `|D| ≤ B`. If the local and compression kernels
are elementary abelian for the same prime `p ≤ B`, the compression kernel has order at most
`p^(Bs)`, and both its normal generation number and the generator numbers of all dual
subrepresentations are at most `εs`, with the same bounds at commutative minimal normal layers.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

/-- Uniform sublinear generation of induced modules at bounded field
characteristic and bounded local dimension. -/
def BoundedInducedUniformGeneration : Prop :=
  ∀ B : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop,
      ∀ (p : ℕ) [Fact p.Prime], p ≤ B →
        ∀ {A V : Type} [Group A] [Finite A] [AddCommGroup V] [Module (ZMod p) V]
          [FiniteDimensional (ZMod p) V] (H : Subgroup A) (σ : Representation (ZMod p) H V),
          H.index = s → Module.finrank (ZMod p) V ≤ B →
          ∃ n : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype σ) n ∧
            (n : ℝ) ≤ ε*s

/-- The actual elementary kernel and all subrepresentations of its dual
inherit sublinear generation at bounded local order and characteristic. -/
theorem bounded_elementary_compression_capacities_of_induced
    (hInd : BoundedInducedUniformGeneration)
    (B : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s : ℕ in atTop,
      ∀ {A D D' : Type} [Group A] [Group D] [Group D'] [Finite A] [Finite D]
        (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) → Nat.card D ≤ B →
        ∀ (ρ : A →* WreathProduct D Q (Fin s))
          (φ : D →* D'), Function.Injective ρ → Function.Surjective (rightHom.comp ρ) →
          ∀ [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
            (p : ℕ) [Fact p.Prime], p ≤ B →
            ∀ (_hLocal : ∀ x : φ.ker, x^p = 1) (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1),
              Nat.card ((WreathProduct.map φ).comp ρ).ker ≤ p^(B*s) ∧
                (normalGenerationNumber ((WreathProduct.map φ).comp ρ).ker : ℝ) ≤ ε*s ∧
                (letI := zmodModule hKernel
                 ∃ n : ℕ, (n : ℝ) ≤ ε*s ∧ SubrepresentationsGeneratedByAtMost
                   (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual n) := by
  filter_upwards [hInd B ε hε, eventually_ge_atTop (1 : ℕ)] with s hs hsPos
  intro A D D' _ _ _ _ _ Q ht hD ρ φ hρ hTop _ _ p _ hpB hLocal hKernel
  let := zmodModule hLocal
  let i : Fin s := ⟨0,by omega⟩
  let H := compressionCoordinateStabilizer ρ i
  let σ : Representation (ZMod p) H (Additive φ.ker) := elementaryCompressionStabilizerRep ρ φ hLocal i
  have hright : Function.Surjective fun a => (ρ a).right := hTop
  have hIndex : H.index = s := by
    rw [compressionCoordinateStabilizer_index ρ hright i, Nat.card_fin]
  have hLocalCard : Nat.card φ.ker ≤ B :=
    (Nat.card_le_card_of_injective φ.ker.subtype φ.ker.subtype_injective).trans hD
  have hKernelCard : Nat.card ((WreathProduct.map φ).comp ρ).ker ≤ p^(B*s) := by
    calc
      _ ≤ (Nat.card φ.ker)^s := by
        simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective
          (fun x j => WreathProduct.kernelCoordinate ρ φ j x)
          (WreathProduct.pi_kernelCoordinate_injective hρ φ)
      _ ≤ (p^B)^s := by
        apply Nat.pow_le_pow_left _ s
        exact hLocalCard.trans (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le B))
      _ = _ := (pow_mul p B s).symm
  have hDim : Module.finrank (ZMod p) (Additive φ.ker) ≤ B := by
    let b := Module.finBasis (ZMod p) (Additive φ.ker)
    have hCard := Nat.card_le_card_of_injective b b.injective
    rw [Nat.card_fin] at hCard
    exact hCard.trans hLocalCard
  obtain ⟨n,hn,hnε⟩ := hs p hpB H σ hIndex hDim
  have hk := elementary_compression_normalGen_le_of_induced_generators
    ρ φ hρ hright hLocal hKernel i n hn
  refine ⟨hKernelCard,(Nat.cast_le.mpr hk).trans hnε,?_⟩
  let := zmodModule hKernel
  have hDualDim : Module.finrank (ZMod p) (Module.Dual (ZMod p) (Additive φ.ker)) ≤ B := by
    rwa [Subspace.dual_finrank_eq]
  obtain ⟨m,hm,hmε⟩ := hs p hpB H σ.dual hIndex hDualDim
  exact ⟨m,hmε,elementary_compression_dual_uniform_of_induced_dual
    ρ φ hρ hright hLocal hKernel i m hm⟩

/-- Select the prime and elementary structure of the actual commutative
compression, and retain its primal, dual and order estimates. -/
theorem bounded_commutative_compression_capacities_of_induced
    (hInd : BoundedInducedUniformGeneration) (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ {A D : Type} [Group A] [Group D] [Finite A] [Finite D]
      (Q : Subgroup (Perm (Fin s))), IsPretransitive Q (Fin s) → Nat.card D ≤ B →
      ∀ (ρ : A →* WreathProduct D Q (Fin s)),
        Function.Injective ρ → Function.Surjective (rightHom.comp ρ) →
        ∀ (N : Subgroup D) [N.Normal], N ≠ ⊥ →
          (∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → IsMulCommutative N →
          let φ := QuotientGroup.mk' N
          let K := ((WreathProduct.map φ).comp ρ).ker
          ∃ (p : ℕ) (hp : p.Prime), p ≤ B ∧
            ∃ (hComm : IsMulCommutative K) (hPow : ∀ x : K, x^p = 1),
              Nat.card K ≤ p^(B*s) ∧ (normalGenerationNumber K : ℝ) ≤ ε*s ∧
                (letI : Fact p.Prime := ⟨hp⟩
                 letI : IsMulCommutative K := hComm
                 letI := zmodModule hPow
                 ∃ n : ℕ, (n : ℝ) ≤ ε*s ∧ SubrepresentationsGeneratedByAtMost
                   (conjRepresentation K p).dual n) := by
  filter_upwards [bounded_elementary_compression_capacities_of_induced hInd B ε hε] with s hs
  intro A D _ _ _ _ Q ht hD ρ hρ hTop N _ hN hMin hComm
  let : IsMulCommutative N := hComm
  let φ := QuotientGroup.mk' N
  obtain ⟨p,hp,hpN,hPowN,hKA,hKP⟩ := commutative_minimal_local_compression_prime_exponent
    ρ hρ N hN hMin
  let : Fact p.Prime := ⟨hp⟩
  let : IsMulCommutative ((WreathProduct.map φ).comp ρ).ker := hKA
  have hPhi : φ.ker = N := QuotientGroup.ker_mk' N
  let : IsMulCommutative φ.ker := by rw [hPhi]; infer_instance
  have hLP : ∀ x : φ.ker, x^p = 1 := by rw [hPhi]; exact hPowN
  have hpB : p ≤ B := (Nat.le_of_dvd Nat.card_pos hpN).trans
    ((Nat.card_le_card_of_injective N.subtype N.subtype_injective).trans hD)
  exact ⟨p,hp,hpB,hKA,hKP,hs Q ht hD ρ φ hρ hTop p hpB hLP hKP⟩

/-- info: 'Erdos1162.bounded_commutative_compression_capacities_of_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_commutative_compression_capacities_of_induced

end Erdos1162

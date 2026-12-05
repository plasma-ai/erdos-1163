module

public import Erdos1162.ConjugationRepresentation
public import Erdos1162.MinimalNormalSubgroup
public import Erdos1162.WreathProduct
public import Erdos1162.WreathProductAction
public import Erdos1162.WreathProductMap

/-!
# Elementary compression kernels of wreath embeddings

For an injection `ρ : A → W(D,Q,I)` and a homomorphism `φ : D → D′`, if `ker φ` is abelian and
killed by `p`, then the compression kernel `ker(WreathProduct.map φ ∘ ρ)` is also abelian and killed
by `p` (`elementary_compression_kernel_properties`). Each block gives a `ℤ/p`-linear map from the
compression kernel into `ker φ` (`elementaryCompressionCoordinate`). For `φ : D → D ⧸ N` with `N` an
abelian minimal normal subgroup of finite `D`, some prime `p` dividing `|N|` kills both `N` and the
compression kernel (`commutative_minimal_local_compression_prime_exponent`).
-/

@[expose] public section

set_option autoImplicit false

open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

section

variable {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
  (ρ : A →* WreathProduct D Q I) (φ : D →* D')

/-- Elementary properties pass to the actual correlated compression kernel
by the jointly injective local coordinate maps. -/
theorem elementary_compression_kernel_properties (hρ : Function.Injective ρ)
    [IsMulCommutative φ.ker] {p : ℕ} (hpow : ∀ x : φ.ker, x^p = 1) :
    IsMulCommutative ((WreathProduct.map φ).comp ρ).ker ∧
      ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1 := by
  constructor
  · refine ⟨⟨fun a b => ?_⟩⟩
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    change WreathProduct.kernelCoordinate ρ φ i (a*b) = WreathProduct.kernelCoordinate ρ φ i (b*a)
    rw [map_mul,map_mul]
    exact IsMulCommutative.is_comm.comm _ _
  · intro a
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    change WreathProduct.kernelCoordinate ρ φ i (a^p) = WreathProduct.kernelCoordinate ρ φ i 1
    rw [map_pow,map_one,hpow]

/-- The field-linear form of one coordinate in an elementary compression. -/
def elementaryCompressionCoordinate [IsMulCommutative φ.ker]
    [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker] {p : ℕ}
    (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1)
    (i : I) :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    Additive ((WreathProduct.map φ).comp ρ).ker →ₗ[ZMod p] Additive φ.ker := by
  letI := zmodModule hLocal
  letI := zmodModule hKernel
  exact (WreathProduct.kernelCoordinate ρ φ i).toAdditive.toZModLinearMap p

@[simp] theorem elementaryCompressionCoordinate_apply [IsMulCommutative φ.ker]
    [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker] {p : ℕ}
    (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1)
    (i : I) (x : Additive ((WreathProduct.map φ).comp ρ).ker) :
    elementaryCompressionCoordinate ρ φ hLocal hKernel i x =
      Additive.ofMul (WreathProduct.kernelCoordinate ρ φ i x.toMul) := rfl

end

/-- An abelian minimal normal local subgroup gives the same prime exponent
on every actual elementary compression kernel, including the trivial kernel. -/
theorem commutative_minimal_local_compression_prime_exponent
    {A D Q I : Type} [Group A] [Group D] [Finite D] [Group Q] [MulAction Q I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (N : Subgroup D) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup D, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card N ∧ (∀ x : N, x^p = 1) ∧
      IsMulCommutative ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker ∧
        ∀ x : ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker, x^p = 1 := by
  obtain ⟨p,hp,hpdvd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  have hpow : ∀ x : N, x^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  let φ := QuotientGroup.mk' N
  have hker : φ.ker = N := QuotientGroup.ker_mk' N
  let : IsMulCommutative φ.ker := by rw [hker]; infer_instance
  have hp' : ∀ x : φ.ker, x^p = 1 := by rw [hker]; exact hpow
  exact ⟨p,hp,hpdvd,hpow,elementary_compression_kernel_properties ρ φ hρ hp'⟩

/-- info: 'Erdos1162.commutative_minimal_local_compression_prime_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commutative_minimal_local_compression_prime_exponent

end Erdos1162

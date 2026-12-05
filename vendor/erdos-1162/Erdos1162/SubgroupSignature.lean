module

public import Erdos1162.ChainSystem
public import Erdos1162.DensityOrder
public import Erdos1162.OddSubdirectFamily
public import Erdos1162.ProductReordering

/-! Signatures of nilpotent subdirect subgroups and the count by signatures.

For a subgroup `H ≤ ∏_{i < t} F i` and a permutation `σ` of `Fin t`, the images
`C_i(j) = Λ^H_i(σ[j+1])` form a chain system. When `H` is subdirect and nilpotent, the reordered
copy `H^σ` lies in the tableau family `𝓕(σ, C)` of that chain system. The signature of `H` for
the weights `w` is the pair `(σ_H, C^H)` of a density order `σ_H` of `H`, fixed by choice, and
the chain system of images along it. Along the signature, the tableau entries are bounded by the
density sequence of `σ_H`. Sorting the nilpotent subdirect subgroups by signature and moving
each class injectively into the tableau family of its signature bounds their number by
`t! (t + 1)^(2^K t) B` when every factor has order at most `K` and every such family has at most
`B` members. -/

@[expose] public section

namespace Erdos1162

open Subgroup

variable {t : ℕ} {F : Fin t → Type*} [∀ i, Group (F i)]

/-- The chain system of images of `H` along a permutation `σ` of `Fin t`:
`C_i(j) = Λ^H_i(σ[j+1])`, the image in factor `i` of the elements of `H` supported on the
labels at positions up to `j`. -/
def imageChainSystem (H : Subgroup (∀ i, F i)) (σ : Equiv.Perm (Fin t)) : ChainSystem F where
  chain i j := imageOver H i (σ '' {k | (k : ℕ) < j + 1})
  monotone_chain i _ _ hj := imageOver_mono H i (Set.image_mono fun k (hk : (k : ℕ) < _ + 1) =>
    show (k : ℕ) < _ + 1 from lt_of_lt_of_le hk (Nat.succ_le_succ (Fin.le_def.mp hj)))

/-- The terms of the chain system of images are `C_i(j) = Λ^H_i(σ[j+1])`. -/
@[simp]
theorem imageChainSystem_chain (H : Subgroup (∀ i, F i)) (σ : Equiv.Perm (Fin t)) (i j : Fin t) :
    (imageChainSystem H σ).chain i j = imageOver H i (σ '' {k | (k : ℕ) < j + 1}) :=
  rfl

/-- For a subdirect `H`, every term of the chain system of images is a normal subgroup. -/
theorem imageChainSystem_chain_normal {H : Subgroup (∀ i, F i)} (hH : IsSubdirect H)
    (σ : Equiv.Perm (Fin t)) (i j : Fin t) : ((imageChainSystem H σ).chain i j).Normal :=
  imageOver_normal (hH i) _

/-- For a nilpotent subdirect `H` and every permutation `σ` of `Fin t`, the reordered copy `H^σ`
lies in the tableau family `𝓕(σ, C)` of the chain system `C` of images of `H` along `σ`. -/
theorem reorderedCopy_mem_tableauFamily {H : Subgroup (∀ i, F i)} (hsub : IsSubdirect H)
    (hnil : Group.IsNilpotent H) (σ : Equiv.Perm (Fin t)) :
    reorderedCopy σ H ∈ (imageChainSystem H σ).tableauFamily σ :=
  ChainSystem.mem_tableauFamily.mpr ⟨isSubdirect_reorderedCopy hsub σ,
    isNilpotent_reorderedCopy hnil σ, fun k => tableauEntry_reorderedCopy σ H k k,
    fun k j => tableauEntry_reorderedCopy σ H k j⟩

/-- The density order `σ_H` of `H` for the weights `w`, fixed once by choice. -/
noncomputable def densityOrder (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) : Equiv.Perm (Fin t) :=
  (exists_isDensityOrder H w).choose

/-- The fixed density order `σ_H` is a density order of `H`. -/
theorem isDensityOrder_densityOrder (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    IsDensityOrder H w (densityOrder H w) :=
  (exists_isDensityOrder H w).choose_spec

/-- The signature `sig(H) = (σ_H, C^H)` of `H` for the weights `w`: the fixed density order
`σ_H` and the chain system `C^H_i(j) = Λ^H_i(σ_H[j+1])` of images along it. -/
noncomputable def signature (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    Equiv.Perm (Fin t) × ChainSystem F :=
  (densityOrder H w, imageChainSystem H (densityOrder H w))

/-- The order of the signature of `H` is the fixed density order `σ_H`. -/
@[simp]
theorem signature_fst (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    (signature H w).1 = densityOrder H w :=
  rfl

/-- The chain system of the signature of `H` is the chain system of images along `σ_H`. -/
@[simp]
theorem signature_snd (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    (signature H w).2 = imageChainSystem H (densityOrder H w) :=
  rfl

/-- A nilpotent subdirect subgroup `H`, reordered along the order `σ` of its signature
`q = sig(H)`, lies in the tableau family `𝓕(q)` of its signature. -/
theorem reorderedCopy_mem_signature_tableauFamily (H : OddSubdirectFamily F) (w : Fin t → ℕ) :
    reorderedCopy (signature H.1 w).1 H.1 ∈ (signature H.1 w).2.tableauFamily (signature H.1 w).1 :=
  reorderedCopy_mem_tableauFamily H.2.1 H.2.2 _

/-- For a subdirect `H`, every term of the chain system of its signature is normal; in
particular so is every diagonal entry `L_k = C^H_{σ_H k}(k)`. -/
theorem signature_chain_normal {H : Subgroup (∀ i, F i)} (hH : IsSubdirect H) (w : Fin t → ℕ)
    (i j : Fin t) : ((signature H w).2.chain i j).Normal :=
  imageChainSystem_chain_normal hH _ i j

/-- With positive weights, the entries of the tableau of the signature `q = sig(H)` are bounded
by the density sequence `c` of `σ_H`: `log₂ |R^q_{k,j}| ≤ c_k · w (σ_H j)` for `j ≤ k`, where
`R^q_{k,j} = C^H_{σ_H j}(k)`. -/
theorem logb_card_signature_chain_le_densitySequence_mul (H : Subgroup (∀ i, F i))
    {w : Fin t → ℕ} (hw : ∀ i, 0 < w i) {j k : Fin t} (hjk : j ≤ k) :
    Real.logb 2 (Nat.card ((signature H w).2.chain ((signature H w).1 j) k)) ≤
      densitySequence H w (signature H w).1 k * w ((signature H w).1 j) :=
  (isDensityOrder_densityOrder H w).logb_card_imageOver_le_densitySequence_mul hw hjk

/-- With positive weights, the diagonal entries of the tableau of the signature `q = sig(H)`
satisfy `log₂ |L^q_k| = c_k · w (σ_H k)`, where `L^q_k = C^H_{σ_H k}(k)`. -/
theorem logb_card_signature_chain_eq_densitySequence_mul (H : Subgroup (∀ i, F i))
    {w : Fin t → ℕ} (hw : ∀ i, 0 < w i) (k : Fin t) :
    Real.logb 2 (Nat.card ((signature H w).2.chain ((signature H w).1 k) k)) =
      densitySequence H w (signature H w).1 k * w ((signature H w).1 k) :=
  logb_card_imageOver_eq_densitySequence_mul H hw _ k

/-- Let every `F i` have order at most `K`, and let `B ≥ 0` bound the size of the tableau
family `𝓕(sig(H))` of the signature of every nilpotent subdirect subgroup `H` of `∏ i, F i`.
Then the number of nilpotent subdirect subgroups is at most `t! (t + 1)^(2^K t) B`. -/
theorem card_oddSubdirectFamily_le_of_card_tableauFamily_le [∀ i, Finite (F i)] {K : ℕ}
    (hK : ∀ i, Nat.card (F i) ≤ K) (w : Fin t → ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ H : OddSubdirectFamily F,
      (Nat.card ((signature H.1 w).2.tableauFamily (signature H.1 w).1) : ℝ) ≤ B) :
    (Nat.card (OddSubdirectFamily F) : ℝ) ≤ t.factorial * (t + 1) ^ (2 ^ K * t) * B := by
  let sig : OddSubdirectFamily F → Equiv.Perm (Fin t) × ChainSystem F := fun H =>
    signature H.1 w
  -- Each class of subgroups with one signature `q` moves injectively into `𝓕(q)`.
  have hclass : ∀ q, (Nat.card {H // sig H = q} : ℝ) ≤ B := by
    intro q
    rcases isEmpty_or_nonempty {H // sig H = q} with hq | ⟨⟨H₀, rfl⟩⟩
    · rw [Nat.card_of_isEmpty, Nat.cast_zero]
      exact hB0
    have hmem : ∀ H : {H // sig H = sig H₀},
        reorderedCopy (sig H₀).1 H.1.1 ∈ (sig H₀).2.tableauFamily (sig H₀).1 := by
      rintro ⟨H, hH⟩
      have h : reorderedCopy (sig H).1 H.1 ∈ (sig H).2.tableauFamily (sig H).1 :=
        reorderedCopy_mem_signature_tableauFamily H w
      rw [hH] at h
      exact h
    have hinj : Function.Injective fun H : {H // sig H = sig H₀} =>
        (⟨reorderedCopy (sig H₀).1 H.1.1, hmem H⟩ : (sig H₀).2.tableauFamily (sig H₀).1) :=
      fun H H' h => Subtype.ext (Subtype.ext
        (reorderedCopy_injective (sig H₀).1 (congrArg Subtype.val h)))
    exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hinj)).trans (hB H₀)
  -- Sum over the signatures.
  calc (Nat.card (OddSubdirectFamily F) : ℝ)
      = ∑ q, (Nat.card {H // sig H = q} : ℝ) := by
        rw [← Nat.card_congr (Equiv.sigmaFiberEquiv sig), Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _q : Equiv.Perm (Fin t) × ChainSystem F, B := Finset.sum_le_sum fun q _ => hclass q
    _ = Nat.card (Equiv.Perm (Fin t) × ChainSystem F) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ t.factorial * (t + 1) ^ (2 ^ K * t) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact_mod_cast card_perm_prod_chainSystem_le F hK

end Erdos1162

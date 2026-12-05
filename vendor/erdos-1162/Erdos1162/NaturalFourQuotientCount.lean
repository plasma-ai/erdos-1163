module

public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.QuartetPairing
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Counts of maps onto quotients of the symmetric groups `S₄` and `S₃`

For a finite group `J`, the number of maps from `J` onto labelled quotients of `S₃` is at most
`3 * |Hom(J, S₃)|` (`card_orbitQuotientMap_perm_three_le`). Every nontrivial normal subgroup of `S₄`
contains the kernel of its action on the three pairings. Comparing quotient maps along this action
bounds the corresponding count for `S₄` by the count for `S₃` plus the number of epimorphisms from
`J` onto `S₄` (`card_orbitQuotientMap_perm_four_le`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048

open Equiv Equiv.Perm
open scoped BigOperators

namespace Erdos1162

/-- Homomorphisms between finite groups form a finite type. -/
local instance natFourFiniteMonoidHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective _ (DFunLike.coe_injective : Function.Injective fun φ : A →* B => (φ : A → B))

/-- A labelled normal subgroup is normal. -/
local instance natFourNormalLabel {A : Type*} [Group A] (K : {K : Subgroup A // K.Normal}) :
    K.1.Normal :=
  K.2

/-! ### Normal subgroups of the symmetric group on three points -/

/-- Each nontrivial permutation of three points has a nontrivial commutator whose
cube is trivial. -/
private theorem perm_three_exists_commutator :
    ∀ a : Perm (Fin 3), a ≠ 1 → ∃ b : Perm (Fin 3),
      a * b * a⁻¹ * b⁻¹ ≠ 1 ∧ (a * b * a⁻¹ * b⁻¹) ^ 3 = 1 := by
  decide

/-- The nontrivial even permutations of three points are all conjugate to any
nontrivial element of order dividing `3`. -/
private theorem perm_three_even_conjugate :
    ∀ x y : Perm (Fin 3), x ^ 3 = 1 → x ≠ 1 → sign y = 1 → y ≠ 1 →
      ∃ k : Perm (Fin 3), k * x * k⁻¹ = y := by
  decide

/-- In a group, the commutator of an element of a normal subgroup with any
element lies in that subgroup. -/
private theorem commutator_mem_of_left_mem {A : Type*} [Group A] {K : Subgroup A}
    (hK : K.Normal) {a : A} (ha : a ∈ K) (b : A) : a * b * a⁻¹ * b⁻¹ ∈ K := by
  have hconj : b * a⁻¹ * b⁻¹ ∈ K := hK.conj_mem _ (K.inv_mem ha) b
  simpa only [mul_assoc] using K.mul_mem ha hconj

/-- The only normal subgroups of `S₃` are `1`, `A₃` and `S₃`. -/
private theorem normal_perm_three_cases (K : Subgroup (Perm (Fin 3))) (hK : K.Normal) :
    K = ⊥ ∨ K = alternatingGroup (Fin 3) ∨ K = ⊤ := by
  rcases K.bot_or_exists_ne_one with hbot | ⟨a, haK, ha1⟩
  · exact Or.inl hbot
  right
  obtain ⟨b, hne, hcube⟩ := perm_three_exists_commutator a ha1
  have hcK : a * b * a⁻¹ * b⁻¹ ∈ K := commutator_mem_of_left_mem hK haK b
  have hAK : alternatingGroup (Fin 3) ≤ K := by
    intro y hy
    by_cases hy1 : y = 1
    · rw [hy1]
      exact K.one_mem
    obtain ⟨k, rfl⟩ := perm_three_even_conjugate _ y hcube hne (mem_alternatingGroup.1 hy) hy1
    exact hK.conj_mem _ hcK k
  by_cases hKA : K ≤ alternatingGroup (Fin 3)
  · exact Or.inl (le_antisymm hKA hAK)
  right
  obtain ⟨z, hzK, hzA⟩ := IsConcreteLE.not_le_iff_exists.1 hKA
  refine eq_top_iff.2 fun y _ => ?_
  by_cases hyA : y ∈ alternatingGroup (Fin 3)
  · exact hAK hyA
  have hz : sign z = -1 := (Int.units_eq_one_or _).resolve_left (mt mem_alternatingGroup.2 hzA)
  have hy : sign y = -1 := (Int.units_eq_one_or _).resolve_left (mt mem_alternatingGroup.2 hyA)
  have hzy : z⁻¹ * y ∈ alternatingGroup (Fin 3) := by
    rw [mem_alternatingGroup, map_mul, map_inv, hz, hy]
    decide
  simpa using K.mul_mem hzK (hAK hzy)

/-- The homomorphism `S₃ → S₃` sending odd permutations to one transposition. -/
private def perm_three_signFlip : Perm (Fin 3) →* Perm (Fin 3) :=
  MonoidHom.mk' (fun g => if sign g = 1 then 1 else swap 0 1) (by decide)

private theorem perm_three_signFlip_ker :
    perm_three_signFlip.ker = alternatingGroup (Fin 3) := by
  have hflip : ∀ g : Perm (Fin 3), perm_three_signFlip g = 1 ↔ sign g = 1 := by
    decide
  ext g
  rw [MonoidHom.mem_ker, mem_alternatingGroup]
  exact hflip g

/-- Every quotient of `S₃` embeds back into `S₃`. -/
private theorem perm_three_quotient_embedding (K : Subgroup (Perm (Fin 3))) [K.Normal] :
    ∃ ι : Perm (Fin 3) ⧸ K →* Perm (Fin 3), Function.Injective ι := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Perm (Fin 3) →* Perm (Fin 3), φ.ker = K := by
    rcases normal_perm_three_cases K inferInstance with rfl | rfl | rfl
    · exact ⟨MonoidHom.id _, MonoidHom.ker_id⟩
    · exact ⟨perm_three_signFlip, perm_three_signFlip_ker⟩
    · exact ⟨1, MonoidHom.ker_one⟩
  exact ⟨(QuotientGroup.kerLift φ).comp (QuotientGroup.quotientMulEquivOfEq hφ.symm).toMonoidHom,
    (QuotientGroup.kerLift_injective φ).comp (MulEquiv.injective _)⟩

/-- `S₃` has at most three normal subgroups. -/
private theorem card_normal_perm_three_le :
    Nat.card {K : Subgroup (Perm (Fin 3)) // K.Normal} ≤ 3 := by
  classical
  have hA0 : alternatingGroup (Fin 3) ≠ ⊥ := by
    intro h
    have hmem : swap (0 : Fin 3) 1 * swap 1 2 ∈ alternatingGroup (Fin 3) := by
      rw [mem_alternatingGroup]
      decide
    rw [h, Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  have hAt : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro h
    have hmem : swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := h ▸ Subgroup.mem_top _
    rw [mem_alternatingGroup] at hmem
    exact absurd hmem (by decide)
  have h0t : (⊥ : Subgroup (Perm (Fin 3))) ≠ ⊤ := bot_ne_top
  let code : {K : Subgroup (Perm (Fin 3)) // K.Normal} → Fin 3 := fun K =>
    if K.1 = ⊥ then 0 else if K.1 = alternatingGroup (Fin 3) then 1 else 2
  have hcode : Function.Injective code := by
    intro K K' h
    apply Subtype.ext
    rcases normal_perm_three_cases K.1 K.2 with h1 | h1 | h1 <;>
      rcases normal_perm_three_cases K'.1 K'.2 with h2 | h2 | h2 <;>
      simp_all [code, Ne.symm hAt, Ne.symm h0t]
  simpa using Nat.card_le_card_of_injective code hcode

/-- Quotient maps onto quotients of `S₃` number at most three times the
homomorphisms into `S₃`. -/
theorem card_orbitQuotientMap_perm_three_le (J : Type*) [Group J] [Finite J] :
    Nat.card (OrbitQuotientMap J (Perm (Fin 3))) ≤ 3 * Nat.card (J →* Perm (Fin 3)) := by
  classical
  let _ : Fintype {K : Subgroup (Perm (Fin 3)) // K.Normal} := Fintype.ofFinite _
  have hfibre : ∀ K : {K : Subgroup (Perm (Fin 3)) // K.Normal},
      Nat.card {f : J →* Perm (Fin 3) ⧸ K.1 // Function.Surjective f} ≤
        Nat.card (J →* Perm (Fin 3)) := by
    intro K
    obtain ⟨ι, hι⟩ := perm_three_quotient_embedding K.1
    refine Nat.card_le_card_of_injective (fun f => ι.comp f.1) fun f f' hff' => ?_
    exact Subtype.ext (MonoidHom.ext fun x => hι (DFunLike.congr_fun hff' x))
  calc Nat.card (OrbitQuotientMap J (Perm (Fin 3)))
      = ∑ K : {K : Subgroup (Perm (Fin 3)) // K.Normal},
          Nat.card {f : J →* Perm (Fin 3) ⧸ K.1 // Function.Surjective f} := Nat.card_sigma
    _ ≤ ∑ _K : {K : Subgroup (Perm (Fin 3)) // K.Normal}, Nat.card (J →* Perm (Fin 3)) :=
        Finset.sum_le_sum fun K _ => hfibre K
    _ = Nat.card {K : Subgroup (Perm (Fin 3)) // K.Normal} * Nat.card (J →* Perm (Fin 3)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    _ ≤ 3 * Nat.card (J →* Perm (Fin 3)) :=
        Nat.mul_le_mul_right _ card_normal_perm_three_le

/-! ### The pairing kernel in `S₄` -/

/-- Each nontrivial permutation of four points has a nontrivial commutator that
fixes the three pairings. -/
private theorem perm_four_exists_commutator :
    ∀ a : Perm (Fin 4), a ≠ 1 → ∃ b : Perm (Fin 4),
      a * b * a⁻¹ * b⁻¹ ≠ 1 ∧ ∀ i : Fin 3, quartetPairFun (a * b * a⁻¹ * b⁻¹) i = i := by
  decide

/-- The nontrivial permutations fixing the three pairings are all conjugate. -/
private theorem perm_four_pairing_conjugate :
    ∀ x y : Perm (Fin 4), (∀ i : Fin 3, quartetPairFun x i = i) →
      (∀ i : Fin 3, quartetPairFun y i = i) → x ≠ 1 → y ≠ 1 →
        ∃ k : Perm (Fin 4), k * x * k⁻¹ = y := by
  decide

/-- Every nontrivial normal subgroup of `S₄` contains the pairing kernel. -/
theorem quartetPairingOnFour_ker_le_of_ne_bot (N : Subgroup (Perm (Fin 4)))
    (hN : N.Normal) (hn : N ≠ ⊥) : quartetPairingOnFour.ker ≤ N := by
  obtain ⟨a, haN, ha1⟩ := N.bot_or_exists_ne_one.resolve_left hn
  obtain ⟨b, hne, hfix⟩ := perm_four_exists_commutator a ha1
  have hcN : a * b * a⁻¹ * b⁻¹ ∈ N := commutator_mem_of_left_mem hN haN b
  intro y hy
  by_cases hy1 : y = 1
  · rw [hy1]
    exact N.one_mem
  have hyfix : ∀ i : Fin 3, quartetPairFun y i = i := fun i =>
    congrArg (fun p : Perm (Fin 3) => p i) (MonoidHom.mem_ker.1 hy)
  obtain ⟨k, rfl⟩ := perm_four_pairing_conjugate _ y hfix hyfix hne hy1
  exact hN.conj_mem _ hcN k

/-! ### Comparing quotient maps along a surjection -/

/-- Composing with an isomorphism of targets matches surjective homomorphisms. -/
private def surjectiveHomCongr {J A B : Type*} [Group J] [Group A] [Group B] (e : A ≃* B) :
    {f : J →* A // Function.Surjective f} ≃ {f : J →* B // Function.Surjective f} where
  toFun f := ⟨e.toMonoidHom.comp f.1, e.surjective.comp f.2⟩
  invFun f := ⟨e.symm.toMonoidHom.comp f.1, e.symm.surjective.comp f.2⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => e.symm_apply_apply (f.1 x))
  right_inv f := Subtype.ext (MonoidHom.ext fun x => e.apply_symm_apply (f.1 x))

/-- If `ker π ≤ K` and `M` is the image of `K`, the quotient by `K` is the
quotient of the target by `M`. -/
private noncomputable def quotientMulEquivOfMapEq {U Q : Type*} [Group U] [Group Q]
    (π : U →* Q) (hπ : Function.Surjective π) (K : Subgroup U) [K.Normal]
    (M : Subgroup Q) [M.Normal] (hKM : K.map π = M) (hK : π.ker ≤ K) : U ⧸ K ≃* Q ⧸ M :=
  have hker : ((QuotientGroup.mk' M).comp π).ker = K := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← hKM, Subgroup.comap_map_eq,
      sup_eq_left.2 hK]
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ ((QuotientGroup.mk'_surjective _).comp hπ))

/-- The image of a labelled normal subgroup under a surjection. -/
private def mapNormalLabel {U Q : Type*} [Group U] [Group Q] (π : U →* Q)
    (hπ : Function.Surjective π) (K : {K : Subgroup U // K.Normal}) :
    {K : Subgroup Q // K.Normal} :=
  ⟨K.1.map π, K.2.map π hπ⟩

/-- Let `π : U → Q` be surjective with kernel inside every nontrivial normal
subgroup. Then the quotient maps onto quotients of `U` number at most those onto
quotients of `Q` plus the epimorphisms onto `U`. -/
theorem card_orbitQuotientMap_le_of_ker_le {U Q : Type*} [Group U] [Finite U] [Group Q]
    [Finite Q] (J : Type*) [Group J] [Finite J] (π : U →* Q) (hπ : Function.Surjective π)
    (hker : ∀ N : Subgroup U, N.Normal → N ≠ ⊥ → π.ker ≤ N) :
    Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitQuotientMap J Q) + Nat.card {f : J →* U // Function.Surjective f} := by
  classical
  let _ : Fintype {K : Subgroup U // K.Normal} := Fintype.ofFinite _
  let _ : Fintype {K : Subgroup Q // K.Normal} := Fintype.ofFinite _
  let trivialLabel : {K : Subgroup U // K.Normal} := ⟨⊥, inferInstance⟩
  let push := mapNormalLabel π hπ
  have hne : ∀ K ∈ Finset.univ.erase trivialLabel, K.1 ≠ ⊥ := fun K hK h0 =>
    (Finset.mem_erase.1 hK).1 (Subtype.ext h0)
  have hcomap : ∀ K ∈ Finset.univ.erase trivialLabel, (K.1.map π).comap π = K.1 := fun K hK => by
    rw [Subgroup.comap_map_eq, sup_eq_left.2 (hker _ K.2 (hne K hK))]
  have hinj : Set.InjOn push (Finset.univ.erase trivialLabel : Set _) := by
    intro K hK K' hK' h
    apply Subtype.ext
    rw [← hcomap K hK, ← hcomap K' hK']
    exact congrArg (fun M : {K : Subgroup Q // K.Normal} => M.1.comap π) h
  have hfibre : ∀ K ∈ Finset.univ.erase trivialLabel,
      Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f} =
        Nat.card {f : J →* Q ⧸ (push K).1 // Function.Surjective f} := fun K hK =>
    Nat.card_congr (surjectiveHomCongr
      (quotientMulEquivOfMapEq π hπ K.1 (push K).1 rfl (hker _ K.2 (hne K hK))))
  have htrivial : Nat.card {f : J →* U ⧸ trivialLabel.1 // Function.Surjective f} =
      Nat.card {f : J →* U // Function.Surjective f} :=
    Nat.card_congr (surjectiveHomCongr QuotientGroup.quotientBot)
  have hsplit : Nat.card (OrbitQuotientMap J U) =
      Nat.card {f : J →* U // Function.Surjective f} +
        ∑ K ∈ Finset.univ.erase trivialLabel,
          Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f} := by
    rw [← htrivial, Finset.add_sum_erase _
      (fun K : {K : Subgroup U // K.Normal} =>
        Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f}) (Finset.mem_univ trivialLabel)]
    exact Nat.card_sigma
  have hrest : ∑ K ∈ Finset.univ.erase trivialLabel,
      Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f} ≤ Nat.card (OrbitQuotientMap J Q) :=
    calc ∑ K ∈ Finset.univ.erase trivialLabel,
          Nat.card {f : J →* U ⧸ K.1 // Function.Surjective f}
        = ∑ K ∈ Finset.univ.erase trivialLabel,
            Nat.card {f : J →* Q ⧸ (push K).1 // Function.Surjective f} :=
          Finset.sum_congr rfl hfibre
      _ = ∑ M ∈ (Finset.univ.erase trivialLabel).image push,
            Nat.card {f : J →* Q ⧸ M.1 // Function.Surjective f} :=
          (Finset.sum_image (f := fun M : {K : Subgroup Q // K.Normal} =>
            Nat.card {f : J →* Q ⧸ M.1 // Function.Surjective f}) hinj).symm
      _ ≤ ∑ M : {K : Subgroup Q // K.Normal},
            Nat.card {f : J →* Q ⧸ M.1 // Function.Surjective f} :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = Nat.card (OrbitQuotientMap J Q) := Nat.card_sigma.symm
  omega

/-- Quotient maps onto quotients of `S₄` number at most those onto quotients of
`S₃` plus the epimorphisms onto `S₄`. -/
theorem card_orbitQuotientMap_perm_four_le (J : Type*) [Group J] [Finite J] :
    Nat.card (OrbitQuotientMap J (Perm (Fin 4))) ≤
      Nat.card (OrbitQuotientMap J (Perm (Fin 3))) +
        Nat.card {f : J →* Perm (Fin 4) // Function.Surjective f} :=
  card_orbitQuotientMap_le_of_ker_le J quartetPairingOnFour quartetPairingOnFour_surjective
    quartetPairingOnFour_ker_le_of_ne_bot

end Erdos1162

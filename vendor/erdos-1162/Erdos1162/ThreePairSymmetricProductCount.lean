module

public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.NaturalFourEpimorphismCount
public import Erdos1162.ThreePairCentralQuotients
public import Erdos1162.ThreePairSixFiveLabel
import all Erdos1162.BinaryCharacterHotTail
import Mathlib.Tactic

/-!
# Maps onto quotients of the product of S_4 with a group of order two

Let `s_m` denote the number of subgroups of `S_m`. For every `b`,
`symmetric_four_binary_quotient_sum_le` bounds the sum of `|OrbitQuotientMap J (S_4 × C₂)|` over
`J ≤ S_b` by `A s_{b+5} + D 2^(b/4) s_{b+2}` for fixed nonnegative constants `A` and `D`. The sum
counts epimorphisms onto each normal quotient of `S_4 × C₂`, and the full-target term uses the bound
`|Aut(S_4)| 2^(b/4)` for epimorphisms onto `S_4` together with the binary characters of `J`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators commutatorElement

namespace Erdos1162

private abbrev S4 := Perm (Fin 4)
private abbrev S3 := Perm (Fin 3)
private abbrev Onto (J Q : Type) [Group J] [Group Q] := {f : J →* Q // Function.Surjective f}

private instance finiteProductHom {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective DFunLike.coe DFunLike.coe_injective

private theorem epi_card_le_quotient_maps_of_cover {J V Q : Type} [Group J] [Group V] [Group Q]
    [Finite J] [Finite V]
    (f : V →* Q) (hf : Function.Surjective f) :
    Nat.card (Onto J Q) ≤ Nat.card (OrbitQuotientMap J V) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let code (g : Onto J Q) : OrbitQuotientMap J V :=
    ⟨⟨f.ker,inferInstance⟩,⟨e.symm.toMonoidHom.comp g.val,e.symm.surjective.comp g.property⟩⟩
  apply Nat.card_le_card_of_injective code
  intro g h he
  have hcode := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  apply Subtype.ext
  ext x
  exact e.symm.injective (DFunLike.congr_fun (congrArg Subtype.val hcode) x)

private theorem epi_card_congr_target {J V Q : Type} [Group J] [Group V] [Group Q]
    (e : Q ≃* V) : Nat.card (Onto J Q) = Nat.card (Onto J V) := by
  let x : Onto J Q ≃ Onto J V :=
    ⟨fun f => ⟨e.toMonoidHom.comp f.val,e.surjective.comp f.property⟩,
      fun f => ⟨e.symm.toMonoidHom.comp f.val,e.symm.surjective.comp f.property⟩,
      fun f => Subtype.ext (MonoidHom.ext fun x => e.symm_apply_apply (f.val x)),
      fun f => Subtype.ext (MonoidHom.ext fun x => e.apply_symm_apply (f.val x))⟩
  exact Nat.card_congr x

private theorem epi_binary_product_le {J V : Type} [Group J] [Group V] [Finite J] [Finite V] :
    Nat.card (Onto J (V × Multiplicative (ZMod 2))) ≤
      Nat.card (Onto J V) * Nat.card (J →* Multiplicative (ZMod 2)) := by
  let B := Multiplicative (ZMod 2)
  let e : (J →* V × B) ≃ (J →* V) × (J →* B) :=
    ⟨fun f => ((MonoidHom.fst V B).comp f,(MonoidHom.snd V B).comp f),
      fun p => p.1.prod p.2,MonoidHom.prod_unique,
      fun p => Prod.ext (MonoidHom.fst_comp_prod p.1 p.2) (MonoidHom.snd_comp_prod p.1 p.2)⟩
  let P : Set ((J →* V) × (J →* B)) := {p | Function.Surjective (e.symm p)}
  let Q : Set ((J →* V) × (J →* B)) := {p | Function.Surjective p.1}
  have hPQ : P ⊆ Q := by
    intro p hp
    change Function.Surjective (e.symm p) at hp
    exact Prod.fst_surjective.comp hp
  calc
    Nat.card (Onto J (V × B)) = Nat.card P := Nat.card_congr e.subtypeEquivOfSubtype'
    _ ≤ Nat.card Q := Nat.card_mono (Set.toFinite Q) hPQ
    _ = _ := (Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd).trans
      (Nat.card_prod (Onto J V) (J →* B))

private theorem symmetric_four_epi_real_le {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    (Nat.card (Onto J S4):ℝ) ≤ Nat.card (S4 ≃* S4)*(2:ℝ)^((1/4:ℝ)*b) := by
  have hc := (Nat.cast_le.mpr (natural_four_epimorphism_card_le J) :
    (Nat.card (Onto J S4):ℝ) ≤ ((2^(b/4)*Nat.card (S4 ≃* S4):ℕ):ℝ))
  push_cast at hc
  rw [mul_comm,← Real.rpow_natCast] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := Nat.cast_div_le (m := b) (n := 4) (α := ℝ)
  linarith

private theorem symmetric_pairing_kernel_absorbed : quartetPairingOnFour.ker ≤
    ⁅(⊤ : Subgroup S4),quartetPairingOnFour.ker⁆ := by
  apply quartetPairingOnFour_ker_le_of_ne_bot _ inferInstance
  intro hbot
  let a : S4 := swap 0 1
  let k : S4 := swap 0 2 * swap 1 3
  have hk : k ∈ quartetPairingOnFour.ker := by
    change quartetPairingOnFour k = 1
    decide +kernel
  have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hk
  rw [hbot,Subgroup.mem_bot] at h
  exact (by decide +kernel : ⁅a,k⁆ ≠ 1) h

private theorem symmetric_four_binary_axis_weight {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (N : Subgroup (S4 × Multiplicative (ZMod 2))) [N.Normal] :
    (Nat.card (Onto J ((S4 × Multiplicative (ZMod 2)) ⧸ N)):ℝ) ≤
      Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2))) +
      Nat.card (S4 ≃* S4)*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (J →* Multiplicative (ZMod 2)) := by
  rcases central_binary_product_quotient_cases quartetPairingOnFour quartetPairingOnFour_surjective
    (fun M hM h => quartetPairingOnFour_ker_le_of_ne_bot M hM h)
    symmetric_pairing_kernel_absorbed N with ⟨f,hf⟩ | ⟨e⟩ | ⟨e⟩
  · have h := epi_card_le_quotient_maps_of_cover (J := J) f hf
    exact (by exact_mod_cast h : (Nat.card (Onto J ((S4 × Multiplicative (ZMod 2)) ⧸ N)):ℝ) ≤
      Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2)))).trans
        (le_add_of_nonneg_right (by positivity))
  · rw [epi_card_congr_target (J := J) e.some]
    have h₁ : (1:ℝ) ≤ Nat.card (J →* Multiplicative (ZMod 2)) := by
      exact_mod_cast (Nat.card_pos (α := J →* Multiplicative (ZMod 2)))
    exact (symmetric_four_epi_real_le J).trans ((le_mul_of_one_le_right (by positivity) h₁).trans
      (le_add_of_nonneg_left (by positivity)))
  · rw [epi_card_congr_target (J := J) e.some]
    have h := epi_binary_product_le (J := J) (V := S4)
    have hr : (Nat.card (Onto J (S4 × Multiplicative (ZMod 2))):ℝ) ≤
        Nat.card (Onto J S4)*Nat.card (J →* Multiplicative (ZMod 2)) := by
      exact_mod_cast h
    exact hr.trans ((mul_le_mul_of_nonneg_right (symmetric_four_epi_real_le J)
      (by positivity)).trans (le_add_of_nonneg_left (by positivity)))

/-- Over all exteriors, the proper symmetric-product axes charge five labels.
The full epimorphism term charges the binary character on two labels. -/
theorem symmetric_four_binary_quotient_sum_le :
    ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ b : ℕ,
      (∑ J : Subgroup (Perm (Fin b)),
        (Nat.card (OrbitQuotientMap J (Perm (Fin 4) × Multiplicative (ZMod 2))):ℝ)) ≤
        A*Nat.card (Subgroup (Perm (Fin (b+5)))) +
          D*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (Subgroup (Perm (Fin (b+2)))) := by
  classical
  let axes : ℝ := Nat.card {N : Subgroup (S4 × Multiplicative (ZMod 2)) // N.Normal}
  let aut : ℝ := Nat.card (S4 ≃* S4)
  refine ⟨axes,axes*aut,by positivity,by positivity,?_⟩
  intro b
  obtain ⟨f,hf⟩ := symmetricThree_binary_faithful_five
  have h₅ : (∑ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2))):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+5)))) := by
    have h := orbitQuotientMap_tail_le b 5 0 0 f.range
    simp only [pow_zero,one_mul,zero_le,ite_true] at h
    exact_mod_cast (show (∑ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2)))) ≤
      Nat.card (Subgroup (Perm (Fin (b+5)))) by
      simpa only [← orbit_quotient_maps_congr _ (MonoidHom.ofInjective hf)] using h)
  have h₂ : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (J →* Multiplicative (ZMod 2)):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+2)))) := by
    have h := orbitQuotientMap_tail_le b 2 0 0 (⊤ : Subgroup (Perm (Fin 2)))
    simp only [pow_zero,one_mul,zero_le,ite_true] at h
    have hh := Finset.sum_le_sum fun (J : Subgroup (Perm (Fin b))) (_ : J ∈ Finset.univ) =>
      binary_character_card_le_quotient_maps J
    exact_mod_cast hh.trans h
  have haxis (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J (S4 × Multiplicative (ZMod 2))):ℝ) ≤ axes*
        (Nat.card (OrbitQuotientMap J (S3 × Multiplicative (ZMod 2))) +
          aut*(2:ℝ)^((1/4:ℝ)*b)*Nat.card (J →* Multiplicative (ZMod 2))) := by
    let : Fintype {N : Subgroup (S4 × Multiplicative (ZMod 2)) // N.Normal} := Fintype.ofFinite _
    rw [OrbitQuotientMap,Nat.card_sigma,Nat.cast_sum]
    apply (Finset.sum_le_sum fun N _ => by
      let := N.property
      exact symmetric_four_binary_axis_weight J N.val).trans_eq
    simp only [axes,aut,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  apply (Finset.sum_le_sum fun J _ => haxis J).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₅ (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity))).trans_eq
      (by ring)

end Erdos1162

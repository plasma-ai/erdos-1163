module

public import Erdos1162.DiagonalCommutatorSignature
public import Erdos1162.NineDiagonalReflection
public import Erdos1162.NineDiagonalSignedComparator
public import Erdos1162.PrimeCharacterBound
public import Erdos1162.QuotientTopLift
public import Erdos1162.SelectedDualKernelSeparation
public import Erdos1162.OrbitFibreMoment
import Erdos1162.QuotientMapComparison

/-!
# Retained-translation epimorphisms in the diagonal nine-point case

For a transitive `U ≤ S₉` with a three-point minimal block in the nontrivial diagonal signed case,
and a normal `N` not containing the translation kernel, `nine_diagonal_retained_epimorphisms_le`
bounds the epimorphisms from `J ≤ S_b` onto `U/N` by the quotient maps from `J` to the group `T`
induced on the three blocks, times `3^(b/3)`, times `|Aut(U/N)|`. One ternary exterior character and
the quotient of the block action control them.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct CenterlessQuotientEpimorphisms

variable (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)]
  {x : Fin 9} {B : Set (Fin 9)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3)

local notation "ρ" => tripleBlockWreath U hB hsize
local notation "L" => MonoidHom.range (tripleBlockComponentMap U hsize)
local notation "σ" => MonoidHom.comp Perm.sign (Subgroup.subtype L)
local notation "E" => nineTripleTranslationKernel U hB hsize
local notation "φ" => tripleBlockSignWreath U hB hsize
local notation "T" => inducedGroup U (blockSystem U B)
local notation "τ" => nineTripleBlockTop U hB hsize

private theorem nine_triple_top_surjective : Function.Surjective τ := by
  intro t
  obtain ⟨a,ha⟩ := toInducedGroup_surjective t
  exact ⟨a,ha⟩

private theorem nine_translation_le_top_kernel : E ≤ MonoidHom.ker τ := by
  intro z hz
  exact (mem_ker_map_comp.mp hz).1

private theorem nine_same_signed_conjugates_in_quotient (N : Subgroup U) [N.Normal]
    {a b : U} (he : QuotientGroup.mk' E a = QuotientGroup.mk' E b)
    {v : U ⧸ N} (hv : v ∈ Subgroup.map (QuotientGroup.mk' N) E) :
    QuotientGroup.mk' N a*v*(QuotientGroup.mk' N a)⁻¹ =
      QuotientGroup.mk' N b*v*(QuotientGroup.mk' N b)⁻¹ := by
  obtain ⟨z,hz,rfl⟩ := hv
  let z' : E := ⟨z,hz⟩
  let e := quartetTernaryKernelEquiv L (tripleBlockComponent_three_dvd U hB hsize)
  let ψ := vectorKernelCoordinates ρ σ e
  have hψ : Function.Injective ψ := vectorKernelCoordinates_injective ρ σ e
    (tripleBlockWreath_injective U hB hsize)
  have hc : MulAut.conjNormal a z' = MulAut.conjNormal b z' := by
    apply hψ
    apply Multiplicative.toAdd.injective
    change (vectorKernelCoordinates ρ σ e (MulAut.conjNormal a z')).toAdd =
      (vectorKernelCoordinates ρ σ e (MulAut.conjNormal b z')).toAdd
    rw [vectorKernelCoordinates_conj ρ σ e quartetTernaryRepresentation
      (quartetTernaryKernelEquiv_conj L (tripleBlockComponent_three_dvd U hB hsize)),
      vectorKernelCoordinates_conj ρ σ e quartetTernaryRepresentation
      (quartetTernaryKernelEquiv_conj L (tripleBlockComponent_three_dvd U hB hsize)),he]
  have hc' := congrArg (fun k : E => (QuotientGroup.mk' N) k.val) hc
  change QuotientGroup.mk' N (a*z*a⁻¹) = QuotientGroup.mk' N (b*z*b⁻¹) at hc'
  simpa only [map_mul,map_inv] using hc'

set_option maxHeartbeats 600000 in
/-- For every literal quotient retaining a nonzero translation, one
ternary exterior character and the quotient of the original block action
control full epimorphisms. -/
theorem nine_diagonal_retained_epimorphisms_le
    (hdiag : ∀ r : U ⧸ E, (φ r).right = 1 → ∀ i j : blockSystem U B, (φ r).left i = (φ r).left j)
    (hreflection : ∃ r : U ⧸ E, (φ r).right = 1 ∧ ∃ i : blockSystem U B, (φ r).left i ≠ 1)
    (N : Subgroup U) [N.Normal] (hkeep : ¬ E ≤ N)
    {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    Nat.card {f : J →* U ⧸ N // Function.Surjective f} ≤
      Nat.card (OrbitQuotientMap J T)*3^(b/3)*Nat.card ((U ⧸ N) ≃* (U ⧸ N)) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hτ := nine_triple_top_surjective U hB hsize
  let : (N.map τ).Normal := (inferInstance : N.Normal).map τ hτ
  let Q := T ⧸ N.map τ
  let π : (U ⧸ N) →* Q := quotientImageTop τ hτ N
  let p : T →* Q := imageTopProjection τ hτ N
  let q := QuotientGroup.mk' N
  let K := Subgroup.map q (MonoidHom.ker τ)
  let W := Subgroup.map q E
  let : W.Normal := (inferInstance : Subgroup.Normal E).map q (QuotientGroup.mk'_surjective N)
  have hπ : Function.Surjective π := quotientImageTop_surjective τ hτ N
  have hK : π.ker = K := quotientImageTop_ker τ hτ N
  have hWK : W ≤ K := Subgroup.map_mono (nine_translation_le_top_kernel U hB hsize)
  obtain ⟨_,_,_,hZ,hD⟩ := nine_diagonal_reflection_retention U hB hsize hdiag hreflection N hkeep
  let eK : π.ker ≃* K := MulEquiv.subgroupCongr hK
  let eD : commutator π.ker ≃* W :=
    ((eK.subgroupMap (commutator π.ker)).trans
      (MulEquiv.subgroupCongr ((map_commutator_of_surjective eK.surjective).trans hD))).trans
        (Subgroup.subgroupOfEquivOfLe hWK)
  have hEval (v : commutator π.ker) : (eD v).val = v.val.val := rfl
  have hcenter (v : π.ker) (hcomm : ∀ w : π.ker, Commute v w) : v = 1 := by
    apply eK.injective
    rw [map_one]
    apply Subgroup.mem_bot.mp
    rw [← hZ]
    apply Subgroup.mem_center_iff.mpr
    intro w
    obtain ⟨z,rfl⟩ := eK.surjective w
    exact ((hcomm z).map eK.toMonoidHom).eq.symm
  obtain ⟨a,_,hcycle⟩ := nine_triple_top_fourth_cycle U hB hsize
  let e := quartetTernaryKernelEquiv L (tripleBlockComponent_three_dvd U hB hsize)
  obtain ⟨χ,hχ⟩ := elementary_wreath_quotient_character_of_cyclic_lift ρ σ e
    quartetTernaryRepresentation (quartetTernaryKernelEquiv_conj L (tripleBlockComponent_three_dvd U hB hsize))
    (tripleBlockWreath_injective U hB hsize) (a^4) (blockSystem.baseBlock U B) hcycle N
  let χD := χ.comp eD.toMonoidHom
  let β (n : ℤ) : MulAut (commutator π.ker) :=
    (eD.trans (MulAut.conjNormal (q (a^4) ^ n))).trans eD.symm
  have hsep (z : commutator π.ker) (hz : ∀ n, χD (β n z) = 1) : z = 1 := by
    apply eD.injective
    rw [map_one]
    apply hχ
    intro n
    have hn := hz n
    change χ (eD (eD.symm (MulAut.conjNormal (q (a^4) ^ n) (eD z)))) = 1 at hn
    simpa only [eD.apply_symm_apply] using hn
  have hs (ψ : {f : J →* Q // Function.Surjective f}) :
      ∃ (C : Type) (_ : Finite C) (signature : Lift π ψ.val → C),
        Nat.card C ≤ 3^(b/3) ∧
          (∀ f g, signature f = signature g → commutatorRestriction π ψ.val f = commutatorRestriction π ψ.val g) := by
    obtain ⟨z,hz⟩ := ψ.property (p (τ a))
    let zpow (n : ℤ) := (z^4)^n
    have hmatch (f : Lift π ψ.val) (n : ℤ) (w : commutator π.ker) :
        (β n w).val.val = f.val.val (zpow n)*w.val.val*(f.val.val (zpow n))⁻¹ := by
      have htop : π (f.val.val z) = p (τ a) := (DFunLike.congr_fun f.property z).trans hz
      obtain ⟨y,hy,hyt⟩ := exists_representative_with_top τ hτ N (f.val.val z) (τ a) htop
      have hsign : QuotientGroup.mk' E ((a^4)^n) = QuotientGroup.mk' E ((y^4)^n) := by
        rw [map_zpow,map_zpow,nine_diagonal_fourth_lifts_same_sign U hB hsize hdiag hyt.symm]
      have hsource : f.val.val (zpow n) = q ((y^4)^n) := by
        change f.val.val ((z^4)^n) = q ((y^4)^n)
        rw [map_zpow,map_zpow,map_pow,map_pow,hy]
      have hconj : (β n w).val.val = q ((a^4)^n)*w.val.val*(q ((a^4)^n))⁻¹ := by
        rw [← hEval (β n w)]
        change (eD (eD.symm (MulAut.conjNormal (q (a^4) ^ n) (eD w)))).val = _
        rw [eD.apply_symm_apply]
        change (q (a^4)^n)*(eD w).val*(q (a^4)^n)⁻¹ = _
        rw [hEval,map_zpow]
      rw [hsource]
      have hw : w.val.val ∈ W := by
        rw [← hEval w]
        exact (eD w).property
      exact hconj.trans (nine_same_signed_conjugates_in_quotient U hB hsize N hsign hw)
    let C := commutator ψ.val.ker →* Multiplicative (ZMod 3)
    let hfin : Finite C := Finite.of_injective (fun c : C => (c : commutator ψ.val.ker → Multiplicative (ZMod 3)))
      DFunLike.coe_injective
    let emb := J.subtype.comp (ψ.val.ker.subtype.comp (commutator ψ.val.ker).subtype)
    have hei : Function.Injective emb := J.subtype_injective.comp
      (ψ.val.ker.subtype_injective.comp (commutator ψ.val.ker).subtype_injective)
    have hC : Nat.card C ≤ 3^(b/3) := by
      rw [Nat.card_congr (MonoidHom.ofInjective hei).monoidHomCongrLeftEquiv]
      exact permutation_prime_character_card_le Nat.prime_three emb.range
    refine ⟨C,hfin,fun f => χD.comp (commutatorRestrictionToDerived π ψ.val f),hC,?_⟩
    intro f g hfg
    exact commutatorRestriction_eq_of_diagonal_signature_eq π ψ.val χD zpow β hmatch hsep hfg
  have hcount := card_epimorphisms_le_quotient_commutator_signatures π hπ hcenter (3^(b/3)) hs
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  have ht := card_surjective_le_card_orbitQuotientMap hp J
  exact hcount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht))

/-- info: 'Erdos1162.nine_diagonal_retained_epimorphisms_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_diagonal_retained_epimorphisms_le

end Erdos1162

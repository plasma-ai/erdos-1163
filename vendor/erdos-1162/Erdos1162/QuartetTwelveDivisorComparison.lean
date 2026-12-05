module

public import Erdos1162.JointCharacterBudget
public import Erdos1162.QuartetCharacterLayers
public import Erdos1162.QuartetSylowCapacity
public import Erdos1162.WreathStabilizerSeedCapacity
import Erdos1162.QuartetSylowStabilizer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Quartet comparison when twelve divides the block count

Let `U` be transitive with a minimal four-point block having `s` translates. Every subrepresentation
of the translation dual needs at most `⌊s/3⌋` generators if `3 ∣ s`
(`quartet_translation_dual_uniform_of_three_dvd`), and every subrepresentation of the ternary
coordinate dual satisfies this bound if `4 ∣ s` (`quartet_ternary_dual_uniform_of_four_dvd`). For
`12 ∣ s`, `quartet_quotient_maps_le_of_twelve_dvd` bounds the quotient-map count from `J ≤ S_b` to
`U` by `D·2^((8/45)sb)` times the count for some `V ≤ S_{2s}`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

variable {w : ℕ} (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
  {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)

set_option maxHeartbeats 500000 in
/-- Three-point Sylow orbits use one binary seed. Every larger Sylow
orbit has room for a full two-vector fibre basis. -/
theorem quartet_translation_dual_uniform_of_three_dvd (hthree : 3 ∣ Nat.card (blockSystem U B)) :
    SubrepresentationsGeneratedByAtMost
      (quartetTranslationSubrepresentation U hB hsize).toRepresentation.dual
      (Nat.card (blockSystem U B)/3) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsPreprimitive (inducedGroup (stabilizer U B) B) B := hB.isPreprimitive_inducedGroup
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let L := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range
  let : MulAction R (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom ρ)
  let : IsPretransitive R (blockSystem U B) := ⟨quartetPairingWreath_top_transitive U hB hsize⟩
  let P : Sylow 3 R := Classical.choice inferInstance
  let S : Subgroup R := P
  let O := orbitRel.Quotient P (blockSystem U B)
  let : Fintype O := Fintype.ofFinite O
  let ℓ : Representation (ZMod 2) L QuartetBinaryPlane := quartetPairingRepresentation.comp L.subtype
  let D := Module.Dual (ZMod 2) QuartetBinaryPlane
  let A : Representation (ZMod 2) R (blockSystem U B → D) := wreathCoordinateRepresentation ρ ℓ.dual
  let basis : Module.Basis (Fin 2) (ZMod 2) D :=
    Module.finBasisOfFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun])
  let representative (o : O) : blockSystem U B := o.out
  let orbitSize (o : O) := Nat.card (orbit P (representative o))
  let t (o : O) := if orbitSize o = 3 then 1 else 2
  have hvector (i : blockSystem U B) (hi : Nat.card (orbit P i) = 3) :
      ∃ v : D, ∀ z : D, z ≠ 0 → ∃ a : S,
        (ρ a.val).right • i = i ∧ ℓ.dual ((ρ a.val).left i) v = z := by
    let H := stabilizer R i
    let K := S.subgroupOf H
    let φ : H →* L := blockCoordinate ρ i
    have hφ : Function.Surjective φ := quartetPairingWreath_fullComponent U hB hsize i
    let E := K.map φ
    have hn : ¬ 3 ∣ K.index := sylow_stabilizer_index_not_dvd_of_orbit_card_dvd_degree P i (by rwa [hi])
    have hnE : ¬ 3 ∣ E.index := fun h => hn (h.trans (K.index_map_dvd hφ))
    have hL : 3 ∣ Nat.card L :=
      quartet_pairing_range_three_dvd (inducedGroup (stabilizer U B) B) hsize
    rw [← E.card_mul_index] at hL
    have hE : 3 ∣ Nat.card E := ((Nat.Prime.dvd_mul Nat.prime_three).mp hL).resolve_right hnE
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 3 hE
    let C := Subgroup.zpowers a
    have hc : Nat.card C = 3 := (Nat.card_zpowers a).trans ha
    let f := L.subtype.comp (E.subtype.comp C.subtype)
    have hf : Function.Injective (quartetPairingRepresentation.comp f) :=
      quartetPairingRepresentation_injective.comp
        (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    obtain ⟨v,_,hv⟩ := quartet_binary_dual_orbit_of_card_three _ hc hf
    refine ⟨v,fun z hz => ?_⟩
    obtain ⟨a,ha⟩ := hv z hz
    obtain ⟨g,hg,hg'⟩ := a.val.property
    refine ⟨⟨g.val,hg⟩,g.property,?_⟩
    change ℓ.dual (φ g) v = z
    rw [hg']
    exact ha
  let seed (o : O) (j : Fin (t o)) : D :=
    if ho : orbitSize o = 3 then (hvector (representative o) ho).choose
    else basis ⟨j.val,by simpa only [t,ho,ite_false] using j.isLt⟩
  have hcover (i : blockSystem U B) : ∃ o : O, ∃ g : S, (ρ g.val).right • representative o = i := by
    let : Setoid (blockSystem U B) := orbitRel P (blockSystem U B)
    let o : O := Quotient.mk' i
    have he : (Quotient.mk' o.out : O) = Quotient.mk' i := Quotient.out_eq' o
    have hr : orbitRel P (blockSystem U B) i o.out := Quotient.exact he.symm
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hr)
    exact ⟨o,g,hg⟩
  have hspan (o : O) : Submodule.span (ZMod 2) (Set.range fun a :
      Fin (t o) × {g : S // (ρ g.val).right • representative o = representative o} =>
        ℓ.dual ((ρ a.2.val.val).left (representative o)) (seed o a.1)) = ⊤ := by
    by_cases ho : orbitSize o = 3
    · apply top_unique
      intro z _
      by_cases hz : z = 0
      · rw [hz]
        exact Submodule.zero_mem _
      obtain ⟨g,hg,hz⟩ := (hvector (representative o) ho).choose_spec z hz
      apply Submodule.subset_span
      refine ⟨(⟨0,by simp [t,ho]⟩,⟨g,hg⟩),?_⟩
      simpa only [seed,dite_eq_left ho] using hz
    · apply top_unique
      calc
        ⊤ = Submodule.span (ZMod 2) (Set.range basis) := basis.span_eq.symm
        _ ≤ Submodule.span (ZMod 2) _ := by
          apply Submodule.span_mono
          rintro _ ⟨j,rfl⟩
          refine ⟨(⟨j.val,by simpa only [t,ho,ite_false] using j.isLt⟩,⟨1,?_⟩),?_⟩
          · rw [Subgroup.coe_one,map_one]
            exact one_smul _ _
          · dsimp only
            rw [Subgroup.coe_one,map_one]
            simp [seed,ho]
            apply LinearMap.ext
            intro y
            rfl
  have hcount : ∑ o, t o ≤ Nat.card (blockSystem U B)/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ o : O, orbitSize o := by
        apply Finset.sum_le_sum
        intro o _
        have hd : 3^1 ∣ Nat.card (blockSystem U B) := by simpa only [pow_one] using hthree
        have hdiv : 3 ∣ orbitSize o := by
          simpa only [pow_one] using prime_pow_dvd_card_orbit_of_sylow P hd (representative o)
        obtain ⟨k,hk⟩ := hdiv
        let : Nonempty (orbit P (representative o)) := ⟨⟨_,mem_orbit_self _⟩⟩
        have hpos : 0 < orbitSize o := Nat.card_pos
        by_cases ho : orbitSize o = 3
        · simp [t,ho]
        · simp only [t,ho,ite_false]
          omega
      _ = Nat.card (blockSystem U B) := by
        dsimp only [orbitSize,representative]
        rw [← Nat.card_sigma]
        exact Nat.card_congr (selfEquivSigmaOrbits P (blockSystem U B)).symm
  have hgen : GeneratedByAtMost (A.comp S.subtype) (Nat.card (blockSystem U B)/3) :=
    wreath_coordinate_generatedBy_of_stabilizer_seeds (ρ.comp S.subtype) ℓ.dual representative t seed
      hcover hspan hcount
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 2) := ⟨by
    change (Nat.card P : ZMod 2) ≠ 0
    rw [ha,Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((3:ℕ) : ZMod 2) ≠ 0)⟩
  have h := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := A) S.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (A.comp S.subtype) hgen)
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h
    (quartetTranslationDualProjection U hB hsize) (quartetTranslationDualProjection_surjective U hB hsize)

/-- Each Sylow-two block orbit contributes one ternary basis vector. This
fits the same joint character bound as the binary translation dual. -/
theorem quartet_ternary_dual_uniform_of_four_dvd (hfour : 4 ∣ Nat.card (blockSystem U B)) :
    SubrepresentationsGeneratedByAtMost
      (wreathCoordinateRepresentation (quartetSignWreath U hB hsize) quartetTernaryRepresentation).dual
      (Nat.card (blockSystem U B)/3) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R := U ⧸ quartetTranslationKernel U hB hsize
  let ρ := quartetPairingWreath U hB hsize
  let σ := Perm.sign.comp (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := ((WreathProduct.map σ).comp ρ).ker
  let T := R ⧸ N
  let φ := quartetSignWreath U hB hsize
  let : MulAction T (blockSystem U B) := MulAction.compHom (blockSystem U B) (wreathTopHom φ)
  let : IsPretransitive T (blockSystem U B) := ⟨fun i j => by
    obtain ⟨a,ha⟩ := quartetPairingWreath_top_transitive U hB hsize i j
    exact ⟨QuotientGroup.mk' N a,ha⟩⟩
  let P : Sylow 2 T := Classical.choice inferInstance
  let S : Subgroup T := P
  let ℓ := quartetTernaryRepresentation
  let D := Module.Dual (ZMod 3) (ZMod 3)
  let θ : Representation (ZMod 3) T (blockSystem U B → D) := wreathCoordinateRepresentation φ ℓ.dual
  let basis : Module.Basis (Fin 1) (ZMod 3) D :=
    Module.finBasisOfFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,CommSemiring.finrank_self])
  have hdiv : 2^2 ∣ Nat.card (blockSystem U B) := by simpa only [Nat.reducePow] using hfour
  have hcount : Nat.card (orbitRel.Quotient P (blockSystem U B)) ≤ Nat.card (blockSystem U B)/4 := by
    simpa only [Nat.reducePow] using card_orbitRel_quotient_le_div_of_sylow P hdiv
  have hgen : GeneratedByAtMost (θ.comp S.subtype) (Nat.card (blockSystem U B)/3) :=
    wreath_coordinate_generatedBy_of_orbit_basis (φ.comp S.subtype) ℓ.dual basis (by
      change Nat.card (orbitRel.Quotient P (blockSystem U B)) * Fintype.card (Fin 1) ≤ _
      rw [Fintype.card_fin,mul_one]
      omega)
  obtain ⟨a,ha⟩ := P.isPGroup'.exists_card_eq
  let : NeZero (Nat.card S : ZMod 3) := ⟨by
    change (Nat.card P : ZMod 3) ≠ 0
    rw [ha,Nat.cast_pow]
    exact pow_ne_zero a (by decide : ((2:ℕ) : ZMod 3) ≠ 0)⟩
  have h := SubrepresentationsGeneratedByAtMost.of_precomp (ρ := θ) S.subtype
    (GeneratedByAtMost.subrepresentations_of_natCard_ne_zero (θ.comp S.subtype) hgen)
  let e := (wreathCoordinateDualEquiv φ ℓ).symm
  exact SubrepresentationsGeneratedByAtMost.of_surjective_intertwining h e.toIntertwiningMap e.toLinearEquiv.surjective

include hB in
set_option maxHeartbeats 500000 in
/-- The original quartet action with `12 ∣ s` has a joint character
comparison on `2*s` labels with exponent `8*s/45`. -/
theorem quartet_quotient_maps_le_of_twelve_dvd (hsize : Nat.card B = 4)
    (h : 12 ∣ Nat.card (blockSystem U B)) :
    ∃ V : Subgroup (Perm (Fin (2*Nat.card (blockSystem U B)))), ∃ D : ℕ,
      ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤
          D*(2:ℝ)^((8/45:ℝ)*(Nat.card (blockSystem U B):ℝ)*b)*Nat.card (OrbitQuotientMap J V) := by
  let s := Nat.card (blockSystem U B)
  let r := s/3
  have hthree : 3 ∣ s := (by decide : 3 ∣ 12).trans h
  have hfour : 4 ∣ s := (by decide : 4 ∣ 12).trans h
  obtain ⟨V,D,hV⟩ := quartet_character_count_of_dual_bounds U hB hsize rfl
    (quartet_translation_dual_uniform_of_three_dvd U hB hsize hthree)
    (quartet_ternary_dual_uniform_of_four_dvd U hB hsize hfour)
  let d := Nat.card U
  let C := 2^d*3^d
  refine ⟨V,D*C^r,fun b J => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hc,h₂,h₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  have hweight : M₂*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul h₂ h₃).trans_eq
    dsimp only [C]
    ring
  have hnat : Nat.card (OrbitQuotientMap J U) ≤
      (D*C^r)*(A₂*A₃)^r*Nat.card (OrbitQuotientMap J V) := by
    calc
      _ ≤ D*M₂^r*M₃^r*Nat.card (OrbitQuotientMap J V) := hV b M₂ M₃ J hc
      _ = D*(M₂*M₃)^r*Nat.card (OrbitQuotientMap J V) := by rw [mul_pow]; ring
      _ ≤ D*(C*(A₂*A₃))^r*Nat.card (OrbitQuotientMap J V) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hweight r))
      _ = _ := by rw [mul_pow]; ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D*C^r:ℕ):ℝ)*((A₂*A₃:ℕ):ℝ)^r*Nat.card (OrbitQuotientMap J V) := by exact_mod_cast hnat
  have hr : r*3 = s := Nat.div_mul_cancel hthree
  have hr' : (r:ℝ) = (s:ℝ)/3 := by
    have hh : (r:ℝ)*3 = (s:ℝ) := by exact_mod_cast hr
    linarith
  have hjoint' : ((A₂*A₃:ℕ):ℝ)^r ≤ (2:ℝ)^((8/45:ℝ)*(s:ℝ)*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^r :=
        pow_le_pow_left₀ (by positivity)
          (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) r
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        rw [hr']
        ring
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hjoint' (by positivity)) (by positivity))

end Erdos1162

/-- info: 'Erdos1162.quartet_quotient_maps_le_of_twelve_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.quartet_quotient_maps_le_of_twelve_dvd

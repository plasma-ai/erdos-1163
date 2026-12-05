module

public import Erdos1162.IndexedWreathCharacterBounds
public import Erdos1162.PrimeTripleJointCharacterBudget
public import Erdos1162.PrimitiveAffineComplement
public import Erdos1162.MinimalBlock
public import Erdos1162.DerangementCycleCover
public import Erdos1162.BoundedSemisimpleCover
import Erdos1162.ComparedOrbitDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison for soluble affine eight-point blocks

Let `U` be transitive with a minimal block `B` of size eight, where the induced block stabilizer has
an abelian minimal normal subgroup and a point stabilizer with a normal subgroup of order seven and
quotient of order dividing three. Then there is `D` with
`|OrbitQuotientMap J U| ≤ D 2^((47/60) v b) |OrbitQuotientMap J U_B|` for every permutation group
`J` of degree `b`, where `v` is the number of blocks and `U_B` the induced action on them
(`eight_affine_soluble_original_block_comparison`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private theorem commutative_exponent_of_card_dvd_prime (G : Type) [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (h : Nat.card G ∣ p) : IsMulCommutative G ∧ ∀ x : G, x^p = 1 := by
  rcases hp.eq_one_or_self_of_dvd _ h with hc|hc
  · let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hc).1
    exact ⟨⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩,fun _ => Subsingleton.elim _ _⟩
  · let : Fact p.Prime := ⟨hp⟩
    refine ⟨(isCyclic_of_prime_card hc).isMulCommutative,fun x => ?_⟩
    rw [← hc]
    exact pow_card_eq_one'

private theorem affine_eight_joint_weight_le (b v j a₂ a₃ a₇ : ℕ)
    (hv : 2*j ≤ v) (h₂ : a₂ ≤ 2^(b/2)) (hj : (a₂*a₃*a₇)^3 ≤ 3^b) :
    ((a₂^j*(a₂*a₃*a₇)^v:ℕ):ℝ) ≤ (2:ℝ)^((47/60:ℝ)*v*b) := by
  have hvR : (2:ℝ)*j ≤ v := by exact_mod_cast hv
  have hB : 2*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast (by omega : 2*(b/2) ≤ b)
  have hleft : (a₂:ℝ)^j ≤ (2:ℝ)^((1/4:ℝ)*v*b) := by
    calc
      _ ≤ (2:ℝ)^((b/2)*j:ℕ) := by
        rw [pow_mul]
        exact_mod_cast Nat.pow_le_pow_left h₂ j
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hvR (Nat.cast_nonneg (α := ℝ) b),
          mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) j)]
  have hright : ((a₂*a₃*a₇:ℕ):ℝ)^v ≤ (2:ℝ)^((8/15:ℝ)*v*b) := by
    calc
      _ ≤ ((2:ℝ)^((8/15:ℝ)*b))^v :=
        pow_le_pow_left₀ (by positivity) (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hj) _
      _ = _ := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
        congr 1
        ring
  have hcast : ((a₂^j*(a₂*a₃*a₇)^v:ℕ):ℝ) = (a₂:ℝ)^j*((a₂*a₃*a₇:ℕ):ℝ)^v := by
    push_cast
    rfl
  rw [hcast]
  apply (mul_le_mul hleft hright (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

/-- The binary translations and the two odd cyclic layers are charged
to a common exterior character budget. A derangement of the original
block action halves the number of binary coordinate tests. -/
theorem eight_affine_soluble_original_block_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 8)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ L : Subgroup (inducedGroup (stabilizer U B) B), L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (V : Subgroup (stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B))) [V.Normal]
    (hV : Nat.card V = 7) (hVq : Nat.card ((stabilizer (inducedGroup (stabilizer U B) B) (⟨x,hB.mem⟩ : B)) ⧸ V) ∣ 3) :
    ∃ (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        D*(2:ℝ)^((47/60:ℝ)*Nat.card (blockSystem U B)*b)*
          Nat.card (OrbitQuotientMap J (inducedGroup U (blockSystem U B))) := by
  classical
  let z : B := ⟨x,hB.mem⟩
  let R := stabilizer (inducedGroup (stabilizer U B) B) z
  let Q := inducedGroup U (blockSystem U B)
  let s := Nat.card (blockSystem U B)
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have htop : Function.Surjective (rightHom.comp ρ) := toInducedGroup_surjective
  let : IsPretransitive Q (blockSystem U B) := inferInstance
  have hNcard : Nat.card N = 8 :=
    (Nat.card_congr (primitive_commutative_normal_eval_equiv hB.isPreprimitive_inducedGroup z N hN)).trans hsize
  obtain ⟨p,hp,hpdiv,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN hmin
  replace hpow : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using hpow a a.2)
  have hp₂ : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (by simpa only [hNcard,Nat.reducePow] using hpdiv : p ∣ (2:ℕ)^3))
  subst p
  let φ := primitive_affine_complement_projection hB.isPreprimitive_inducedGroup z N hN
  have hφ : φ.ker = N := primitive_affine_complement_projection_ker hB.isPreprimitive_inducedGroup z N hN
  let : IsMulCommutative φ.ker := by rw [hφ]; infer_instance
  have hpowφ : ∀ a : φ.ker, a^2 = 1 := by rw [hφ]; exact hpow
  have hcφ : Nat.card φ.ker ≤ 2^3 := by simpa only [hφ,hNcard] using (by decide : 8 ≤ (2:ℕ)^3)
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  obtain ⟨q,r,hr,seeds,hcover⟩ := exists_cycle_cover_of_pretransitive (Q := Q) hB.two_le_card_blockSystem
  obtain ⟨g,hg⟩ := htop q
  change (ρ g).right = q at hg
  have hgcover (i : (blockSystem U B)) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    simpa only [hg] using hcover i
  have hr' : 2*r ≤ Nat.card (blockSystem U B) := by omega
  obtain ⟨D₂,t₂,ht₂,h₂⟩ := binary_cycle_wreath_compression_maps_le ρ hρ φ hpowφ 3 hcφ g seeds hr' hgcover
  let F := ((WreathProduct.map φ).comp ρ).range
  let ρF := F.subtype
  let ψ := QuotientGroup.mk' V
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hψ : Nat.card ψ.ker = 7 := by dsimp [ψ]; rw [QuotientGroup.ker_mk',hV]
  obtain ⟨hcommψ,hpowψ⟩ := commutative_exponent_of_card_dvd_prime ψ.ker 7 (by decide)
    (by rw [hψ])
  let : IsMulCommutative ψ.ker := hcommψ
  obtain ⟨D₇,h₇⟩ := elementary_indexed_wreath_compression_maps_le ρF F.subtype_injective ψ 7 hpowψ 1
    (by rw [hψ,pow_one])
  let T := ((WreathProduct.map ψ).comp ρF).range
  let ρT := T.subtype
  let χ : (R ⧸ V) →* PUnit := 1
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hχ : Nat.card χ.ker ∣ 3 := χ.ker.card_subgroup_dvd_card.trans hVq
  obtain ⟨hcommχ,hpowχ⟩ := commutative_exponent_of_card_dvd_prime χ.ker 3 Nat.prime_three hχ
  let : IsMulCommutative χ.ker := hcommχ
  obtain ⟨D₃,h₃⟩ := elementary_indexed_wreath_compression_maps_le ρT T.subtype_injective χ 3 hpowχ 1
    (by simpa only [pow_one] using Nat.le_of_dvd (by decide : 0<3) hχ)
  let L := ((WreathProduct.map χ).comp ρT).range
  let f : L →* Q := rightHom.comp L.subtype
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact WreathProduct.ext (fun _ => Subsingleton.elim _ _) h
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨a,ha⟩ := htop q
    refine ⟨((WreathProduct.map χ).comp ρT).rangeRestrict
      (((WreathProduct.map ψ).comp ρF).rangeRestrict (((WreathProduct.map φ).comp ρ).rangeRestrict a)),ha⟩
  let e : L ≃* Q := MulEquiv.ofBijective f ⟨hf,hsurj⟩
  have hFcard : Nat.card F ≤ Nat.card U := Nat.card_le_card_of_surjective _ ((WreathProduct.map φ).comp ρ).rangeRestrict_surjective
  have hTcard : Nat.card T ≤ Nat.card U :=
    (Nat.card_le_card_of_surjective _ ((WreathProduct.map ψ).comp ρF).rangeRestrict_surjective).trans hFcard
  let j := s/2
  have hj : 2*j ≤ s := by dsimp [j]; omega
  have ht : t₂ ≤ j+s := by change 2*t₂ ≤ 3*s at ht₂; dsimp [j]; omega
  let d := Nat.card U
  let A := (2^(d*d))^t₂*(3^(d*d))^s*(7^(d*d))^s
  refine ⟨D₂*D₇*D₃*A,fun b J => ?_⟩
  obtain ⟨M₂,M₃,M₇,a₂,a₃,a₇,hchar,hM₂,hM₃,hM₇,ha₂,ha₃,ha₇,hjoint,hbinary⟩ :=
    exists_bounded_index_joint_character_budget_two_three_seven J d Nat.card_pos
  have h₂' := h₂ b J M₂ (fun S hSJ hi => (hchar S hSJ hi).1)
  have h₇' := h₇ b J M₇ (fun S hSJ hi => (hchar S hSJ (hi.trans hFcard)).2.2)
  have h₃' := h₃ b J M₃ (fun S hSJ hi => (hchar S hSJ (hi.trans hTcard)).2.1)
  change _ ≤ _ * _ * Nat.card (OrbitQuotientMap J L) at h₃'
  rw [orbit_quotient_maps_congr J e] at h₃'
  simp only [one_mul] at h₇' h₃'
  have hmul : Nat.card (OrbitQuotientMap J U) ≤
      (D₂*D₇*D₃)*(M₂^t₂*M₃^s*M₇^s)*Nat.card (OrbitQuotientMap J Q) := by
    apply (h₂'.trans (Nat.mul_le_mul_left _ (h₇'.trans (Nat.mul_le_mul_left _ h₃')))).trans_eq
    ring
  have hweight : M₂^t₂*M₃^s*M₇^s ≤ A*(a₂^j*(a₂*a₃*a₇)^s) := by
    calc
      _ ≤ (2^(d*d)*a₂)^t₂*(3^(d*d)*a₃)^s*(7^(d*d)*a₇)^s :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hM₂ _) (Nat.pow_le_pow_left hM₃ _))
          (Nat.pow_le_pow_left hM₇ _)
      _ = A*(a₂^t₂*a₃^s*a₇^s) := by simp only [A,mul_pow]; ring
      _ ≤ A*(a₂^(j+s)*a₃^s*a₇^s) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha₂ ht)))
      _ = _ := by simp only [pow_add,mul_pow]; ring
  have hpoint := hmul.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (D₂*D₇*D₃) hweight))
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      ((D₂*D₇*D₃:ℕ):ℝ)*((A:ℝ)*((a₂^j*(a₂*a₃*a₇)^s:ℕ):ℝ))*Nat.card (OrbitQuotientMap J Q) := by
    exact_mod_cast hpoint
  calc
    _ ≤ _ := hreal
    _ ≤ ((D₂*D₇*D₃:ℕ):ℝ)*((A:ℝ)*(2:ℝ)^((47/60:ℝ)*s*b))*Nat.card (OrbitQuotientMap J Q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (affine_eight_joint_weight_le b s j a₂ a₃ a₇ hj hbinary hjoint) (Nat.cast_nonneg A)) (by positivity))
        (by positivity)
    _ = _ := by push_cast; ring

end Erdos1162

/-- info: 'Erdos1162.eight_affine_soluble_original_block_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.eight_affine_soluble_original_block_comparison

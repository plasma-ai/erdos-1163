module

public import Erdos1162.AffineBlockKernelCharts
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.ElementaryWreathCharacterChart

public import Erdos1162.JointPrimeQuotientComparison
public import Erdos1162.MinimalBlock
public import Erdos1162.WreathFibreCycleCoverCapacity
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Character comparison for odd affine blocks

For a transitive `U ≤ S_w` with a minimal block of odd size at least five whose component has a
nontrivial commutative normal subgroup, `odd_affine_block_comparison` finds `L ≤ S_v` and `D`, `η`
with margin `3/32 ≤ ⌊w/2⌋/4 - η - v/8` such that the quotient maps from any `J ≤ S_b` to `U` number
at most `D·2^(ηb)` times those to `L`. The comparison uses a common exterior character through
inverse pairs of translations.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped IsMulCommutative Pointwise

namespace Erdos1162

open WreathProduct

private theorem elementary_normal_finrank_eq_of_card {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [IsMulCommutative N] {p d : ℕ} [Fact p.Prime]
    (hpow : ∀ a : N, a^p = 1) (hcard : Nat.card N = p^d) :
    let := zmodModule hpow
    Module.finrank (ZMod p) (Additive N) = d := by
  let := zmodModule hpow
  let : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive N)
  have hA : Nat.card (Additive N) = p^d := (Nat.card_congr Additive.toMul).trans hcard
  rw [hA,Nat.card_zmod] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm

private theorem elementary_normal_finrank_le_one_of_card {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [IsMulCommutative N] [Fact (Nat.Prime 2)]
    (hpow : ∀ a : N, a^2 = 1) (hcard : Nat.card N ≤ 2) :
    let := zmodModule hpow
    Module.finrank (ZMod 2) (Additive N) ≤ 1 := by
  let := zmodModule hpow
  let : Module.Finite (ZMod 2) (Additive N) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive N)
  rw [Nat.card_congr Additive.toMul,Nat.card_zmod] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← h]
  exact hcard

private theorem elementary_wreath_quotient_separator
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D] [Group Q] [MulAction Q I] [Fintype I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (N : Subgroup D) [N.Normal] [IsMulCommutative N] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ a : N, a^p = 1) (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hI : 2 ≤ Nat.card I) :
    let := zmodModule hpow
    let K := ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker
    IsMulCommutative (QuotientGroup.mk' K).ker ∧
      OrbitFibre.SeparatesKernelQuotients (QuotientGroup.mk' K) (Multiplicative (ZMod p))
        (Module.finrank (ZMod p) (Additive N) * (Nat.card I/2)) := by
  let := zmodModule hpow
  let : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  let φ := QuotientGroup.mk' N
  let ρ' := QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)
  let τ := elementaryNormalQuotientRepresentation N hpow
  let E : φ.ker ≃* Multiplicative (Additive N) := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)
  have hτ := elementaryNormalQuotientRepresentation_chart N hpow
  have hTop' := wreath_quotient_top_pretransitive ρ φ hTop
  have hgen := wreath_coordinate_dual_of_pretransitive ρ' τ hTop' hI
  have hsep := elementary_wreath_separates_of_ambient_dual ρ φ E τ hτ hρ hgen
  let K := ((WreathProduct.map φ).comp ρ).ker
  let e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).trans
    (elementaryWreathKernelEquiv ρ φ E τ hτ hρ)
  exact ⟨isMulCommutative_iff.mpr (fun x y => e.injective (by rw [map_mul,map_mul,mul_comm])),hsep⟩

private theorem odd_affine_degree_bound {p d : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hr : 5 ≤ p^d) : 64*d+7 ≤ 15*p^d := by
  have hp3 : 3 ≤ p := by
    have htwo := hp.two_le
    have hne : p ≠ 2 := by
      intro h
      subst p
      exact (show ¬Odd (2:ℕ) by decide) hpo
    omega
  cases d with
  | zero => norm_num at hr
  | succ d =>
    cases d with
    | zero => simp only [zero_add,pow_one] at hr ⊢; omega
    | succ k =>
      change 64*(k+2)+7 ≤ 15*p^(k+2)
      clear hr

      induction k with
      | zero =>
        have h := Nat.pow_le_pow_left hp3 2
        norm_num at h ⊢
        omega
      | succ k ih =>
        change 64*(k+2)+7 ≤ 15*p^(k+2) at ih

        change 64*(k.succ+2)+7 ≤ 15*p^(k.succ+2)
        have hmul := Nat.mul_le_mul_left (15*p^(k+2)) hp3
        have hnext : 15*p^(k.succ+2) = (15*p^(k+2))*p := by
          rw [show k.succ+2 = (k+2)+1 by omega,pow_succ,mul_assoc]
        rw [hnext]
        omega

private theorem odd_affine_block_gap {p d s w : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hr : 5 ≤ p^d) (hs : 2 ≤ s) (hw : p^d * s = w) :
    (11/60:ℝ) ≤ ((w/2:ℕ):ℝ)/4-(8/15:ℝ)*(d*(s/2):ℕ)-(((p^d-1)/2)*s:ℕ)/8 := by
  obtain ⟨a,ha⟩ := hpo.pow (n := d)
  have hdeg : p^d = 2*a+1 := by simpa [two_mul] using ha
  have hv : (p^d-1)/2 = a := by omega
  have hw' : w = s + 2*(a*s) := by rw [← hw,hdeg,add_mul,one_mul,mul_assoc,add_comm]
  have hdiv : w/2 = s/2 + a*s := by rw [hw',Nat.add_mul_div_left s (a*s) (by decide)]
  have hb := odd_affine_degree_bound hp hpo hr
  rw [hdeg] at hb
  have hbR : (64:ℝ)*d + 7 ≤ 15*(2*(a:ℝ)+1) := by exact_mod_cast hb
  have hcoef : (11/60:ℝ) ≤ ((a:ℝ)+1)/4 - 8/15*d := by linarith only [hbR]
  have hq : (1:ℝ) ≤ ((s/2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ s/2 from by omega)
  have hm : (2:ℝ)*(a:ℝ)*((s/2:ℕ):ℝ) ≤ ((a*s:ℕ):ℝ) := by
    exact_mod_cast (show 2*a*(s/2) ≤ a*s from by
      rw [mul_comm 2 a,mul_assoc]
      exact Nat.mul_le_mul_left a (by omega))
  calc
    (11/60:ℝ) ≤ (11/60)*((s/2:ℕ):ℝ) := by linarith only [hq]
    _ ≤ (((a:ℝ)+1)/4 - 8/15*d)*((s/2:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [hv,hdiv]
      push_cast at hm ⊢
      nlinarith only [hm]

set_option maxHeartbeats 500000 in
/-- Odd affine fibres of degree at least five admit a common exterior
character comparison through inverse pairs of their translations. -/
theorem odd_affine_block_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hOdd : Odd (Nat.card B))
    (hr : 5 ≤ Nat.card B)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N]
    (hN : N ≠ ⊥) :
    ∃ (v : ℕ) (L : Subgroup (Perm (Fin v))) (D η : ℝ), 0 ≤ D ∧
      (3/32:ℝ) ≤ ((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8 ∧
      ∀ b (J : Subgroup (Perm (Fin b))),
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤ D*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J L) := by
  classical
  let x₀ : B := ⟨x,hB.mem⟩
  obtain ⟨p,d,hp,hSize⟩ := primitive_commutative_minimal_normal_degree_prime_power
    hB.isPreprimitive_inducedGroup x₀ N hN
    (primitive_commutative_normal_is_minimal hB.isPreprimitive_inducedGroup x₀ N)
  have hR : 5 ≤ p^d := hSize ▸ hr
  have hd : 1 ≤ d := by
    by_contra! h
    have he : d = 0 := by omega
    norm_num [he] at hR
  have hpo : Odd p := (Nat.odd_pow_iff (by omega : d ≠ 0)).mp (hSize ▸ hOdd)
  have hp2 : p.Coprime 2 := hpo.coprime_two_right
  let s := Nat.card (blockSystem U B)
  have hs : 2 ≤ s := hB.two_le_card_blockSystem
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hNpow := primitive_commutative_normal_pow_eq_one_of_prime_power
    hB.isPreprimitive_inducedGroup x₀ N hN hp hSize
  let := zmodModule hNpow
  have hNcard := (Nat.card_congr
    (primitive_commutative_normal_eval_equiv hB.isPreprimitive_inducedGroup x₀ N hN)).trans hSize
  have hNdim := elementary_normal_finrank_eq_of_card N hNpow hNcard
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) (inducedGroup U (blockSystem U B))
      (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding (Classical.arbitrary _)
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective _
  have hTop (i j : blockSystem U B) : ∃ a : U, (ρ a).right • i = j := MulAction.exists_smul_eq U i j
  let φ := QuotientGroup.mk' N
  let K := ((WreathProduct.map φ).comp ρ).ker
  let π := QuotientGroup.mk' K
  let ρ' := QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ)
  have hρ' : Function.Injective ρ' :=
    QuotientGroup.kerLift_injective ((WreathProduct.map φ).comp ρ)
  obtain ⟨hComm,hsep⟩ := elementary_wreath_quotient_separator ρ hρ N hNpow hTop hs
  let : IsMulCommutative π.ker := hComm
  have hsep' : OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) (d*(s/2)) := by
    simpa only [hNdim] using hsep
  obtain ⟨a,ha⟩ :=
    primitive_affine_inverse_pair_compression hB.isPreprimitive_inducedGroup x₀ N hN hOdd
  let T := a.ker
  obtain ⟨hTComm,hTpow⟩ := commutative_exponent_two_of_card_le_two T ha
  let : IsMulCommutative T := hTComm
  let := zmodModule hTpow
  have hTdim := elementary_normal_finrank_le_one_of_card T hTpow ha
  let ψ := QuotientGroup.mk' T
  let R := ((WreathProduct.map ψ).comp ρ').ker
  let q := QuotientGroup.mk' R
  let ρ'' := QuotientGroup.kerLift ((WreathProduct.map ψ).comp ρ')
  have hρ'' : Function.Injective ρ'' :=
    QuotientGroup.kerLift_injective ((WreathProduct.map ψ).comp ρ')
  have hTop' := wreath_quotient_top_pretransitive ρ φ hTop
  obtain ⟨hComm',hsep''⟩ := elementary_wreath_quotient_separator ρ' hρ' T hTpow hTop' hs
  let : IsMulCommutative q.ker := hComm'
  have ht : Module.finrank (ZMod 2) (Additive T) * (s/2) ≤ d*(s/2) :=
    Nat.mul_le_mul_right _ (hTdim.trans hd)
  obtain ⟨D,hCount⟩ := quotient_maps_le_of_joint_coprime_character_bounds π
    (QuotientGroup.mk'_surjective K) q (QuotientGroup.mk'_surjective R) hp.pos Nat.prime_two.pos
    hp2 hsep' hsep'' (le_refl (d*(s/2))) ht
  let u := QuotientGroup.lift T a le_rfl
  have hu : Function.Injective u := (QuotientGroup.injective_lift_iff T a le_rfl).mpr rfl
  have hV : 0 < (Nat.card B-1)/2 := by omega
  let : NeZero ((Nat.card B-1)/2) := ⟨Nat.ne_of_gt hV⟩
  obtain ⟨g,hg⟩ := wreath_faithful_comparator ρ'' hρ'' u hu
  let η : ℝ := (8/15:ℝ)*(d*(s/2):ℕ)
  refine ⟨_,g.range,D,η,by positivity,?_,?_⟩
  · have hw : p^d * s = w := by simpa only [hSize,Nat.card_fin] using hB.card_mul_card_blockSystem
    simpa only [η,hSize,Fintype.card_eq_nat_card] using (show (3/32:ℝ) ≤ _ from (by norm_num : (3/32:ℝ) ≤ 11/60).trans
      (odd_affine_block_gap hp hpo hR hs hw))
  · intro b J
    have h := hCount b J
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hg)] at h
    exact h

end Erdos1162

/-- info: 'Erdos1162.odd_affine_block_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_affine_block_comparison

module

public import Erdos1162.AffineFixedSourceCharacters
public import Erdos1162.NineAffineProjectiveQuotient
public import Erdos1162.NaturalFourQuotientCount
public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.PointStabilizerJordan
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Deletion of even primitive affine actions

Let `U` be primitive of even degree `w ≥ 6` with an abelian minimal normal subgroup. Assuming the
coarse bound `|Sub(S_n)| ≤ 2^((1/16 + δ) n²)` for every `δ > 0` and large `n`, the subgroups with a
marked orbit with local action `U` have family ratio eventually at most a constant times
`2^(-n/256)/n` times the sum of the total ratios in smaller degrees
(`even_primitive_affine_local_forward_row`). In the proof the point stabilizer pays for the proper
quotients, and a single binary translation character pays for the epimorphisms onto `U`.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

private theorem exists_binary_translation_character {w : ℕ} (hw : Even w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ χ : N →* Multiplicative (ZMod 2), ∃ z : N, χ z ≠ 1 := by
  have hc := (Nat.card_congr (primitive_commutative_normal_eval_equiv hU x N hne)).trans (Nat.card_fin w)
  obtain ⟨p,hp,_,he⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace he : ∀ a : N, a^p = 1 := fun a => Subtype.ext (by simpa using he a a.2)
  let : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p N := fun a => ⟨1,by simpa only [pow_one] using he a⟩
  obtain ⟨d,hd⟩ := hP.exists_card_eq
  have hdvd : 2 ∣ p^d := hd ▸ hc.symm ▸ even_iff_two_dvd.mp hw
  have hp₂ := Nat.prime_two.dvd_of_dvd_pow hdvd
  have htwo := (Nat.dvd_prime hp).mp hp₂ |>.resolve_left (by decide)
  subst p
  let : Module (ZMod 2) (Additive N) := zmodModule he
  obtain ⟨z,hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2)
    (show Additive.ofMul z ≠ 0 from hz)
  exact ⟨f.toAddMonoidHom.toMultiplicative,z,hf⟩

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- In even local degree at least six the point stabilizer pays for the proper
quotients. A single binary character pays for epimorphisms onto the original group. -/
theorem even_primitive_affine_local_forward_row {w : ℕ} (hw : Even w) (hw₆ : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  let x : Fin w := ⟨0,by omega⟩
  let L := pointStabilizerComparator U x
  let q := QuotientGroup.mk' N
  have hself := (primitive_commutative_normal_centralizer_eq hU x N hne).le
  have hproper (M : Subgroup U) (hM : M.Normal) (hMbot : M ≠ ⊥) : N ≤ M := by
    let := hM
    exact primitive_commutative_minimal_normal_le_nontrivial_normal hU x N hne hmin M hMbot
  let : IsPretransitive N (Fin w) := ⟨fun a b => by
    obtain ⟨g,hg⟩ := (primitive_commutative_normal_eval_equiv hU a N hne).surjective b
    exact ⟨g,hg⟩⟩
  obtain ⟨π,hπ⟩ := quotient_has_point_stabilizer_comparator U x N
  obtain ⟨χ,z,hz⟩ := exists_binary_translation_character hw U hU x N hne hmin
  let A := Nat.card (U ≃* U)
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        Nat.card (OrbitQuotientMap J L)+(A:ℝ)*(2:ℝ)^((1/2:ℝ)*b) := by
    have hsplit := card_orbitQuotientMap_le_of_ker_le J q
      (QuotientGroup.mk'_surjective N) (by simpa [q,QuotientGroup.ker_mk'] using hproper)
    have hepi := affine_fixed_source_epimorphisms_le_prime_characters N hne hproper hself
      (by decide : Nat.Prime 2) J χ ⟨z,hz⟩
    have hh := hsplit.trans (Nat.add_le_add (orbitQuotientMap_card_le_of_surjective J π hπ) hepi)
    have hr : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        Nat.card (OrbitQuotientMap J L)+(A:ℝ)*(2:ℝ)^(b/2) := by exact_mod_cast hh
    apply hr.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg A)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : ((b/2:ℕ):ℝ)*2 ≤ b := by exact_mod_cast Nat.div_mul_le_self b 2
    linarith
  have hhalf : (2:ℝ)*((w/2:ℕ):ℝ) = (w:ℝ) := by
    exact_mod_cast (show 2*(w/2) = w by obtain ⟨k,hk⟩ := hw; omega)
  have hpred : ((w-1:ℕ):ℝ) = (w:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ w)]; norm_num
  have hwr : (6:ℝ) ≤ w := by exact_mod_cast hw₆
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence_additive w (w-1) 0 U L
    1 0 A (1/2) (by norm_num) (Nat.cast_nonneg A) (by linarith) (by linarith)
    (.of_forall fun b J => by
      simpa only [zero_mul,Real.rpow_zero,pow_zero,one_mul,mul_one] using hweight b J)
    hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by omega) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [neg_le_neg_iff,le_min_iff]
  constructor <;> linarith

end Erdos1162

/-- info: 'Erdos1162.even_primitive_affine_local_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_primitive_affine_local_forward_row

module

public import Erdos1162.FourQuartetColdComparison
import Mathlib.Tactic.Ring

/-!
# Cold marked rows through a smaller retained action

Fix `U ≤ S_w`, `V ≤ S_v` with `v < w`. Suppose that on every four-quartet cold exterior `J ≤ S_b`
for `|U|`, the count of epimorphisms onto quotients of `U`, summed over normal denominators, is at
most `A 2^(η b)` times the corresponding count for `V`, where `A,η ≥ 0` and
`η + 1/32 + 1/8 ≤ ⌊(w-v)/2⌋/4`. Then `binary_character_cold_marked_row` eventually bounds the marked
family ratio in degree `b+w` by `K 2^(-b/64) · ordinaryRatio (b+v)`, where `ordinaryRatio` is the
all-subgroup family ratio.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

private theorem comparison_extra_placement_le {w v : ℕ} (hv : v ≤ w) (η : ℝ) (hη : 0 ≤ η) :
    ∀ᶠ b : ℕ in atTop,
      ((b+w).descFactorial w:ℝ)*(2:ℝ)^(η*b) ≤
        ((b+w).descFactorial (w-v):ℝ)*((w+1:ℕ):ℝ)^v*(2:ℝ)^((η+1/32)*((b+v:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow w v
    (c := 1/32) (by norm_num)] with b hpoly
  replace hpoly : ((b+w:ℕ):ℝ)^v*(2:ℝ)^(-(1/32:ℝ)*b) ≤
      ((w+1:ℕ):ℝ)^v*(2:ℝ)^(-((1/32:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*b/2+-(1/32)*b = -((1/32)/2)*b by ring] at h
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+w:ℕ):ℝ)^v := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+v) v).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left hv b) v)
  have hscale : (2:ℝ)^(-((1/32:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/32:ℝ)*b) ≤ ((w+1:ℕ):ℝ)^v := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    apply hpoly.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ ((w+1:ℕ):ℝ)^v)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+w) (Nat.sub_le w v)
  rw [show b+w-(w-v) = b+v by omega, show w-(w-v) = v by omega] at hfactor
  have hshift : (2:ℝ)^((η+1/32)*b) ≤ (2:ℝ)^((η+1/32)*((b+v:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b v) (by positivity)
  have hsplit : (2:ℝ)^(η*b) = (2:ℝ)^(-(1/32:ℝ)*b)*(2:ℝ)^((η+1/32)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+w).descFactorial (w-v):ℝ)*
        (((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/32:ℝ)*b))*(2:ℝ)^((η+1/32)*b) := by
      rw [← hfactor,Nat.cast_mul,hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

/-- Retaining a literal smaller action with a sufficiently low character
cost bounds the marked family on exteriors below the binary threshold. -/
theorem binary_character_cold_marked_row {w v : ℕ}
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v))) (hv : v < w)
    (A η : ℝ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hgap : η+1/32+1/8 ≤ ((((w-v)/2:ℕ):ℝ)/4))
    (hweight : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), FourQuartetColdExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤ A*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J V)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+v) := by
  classical
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget (w-v) (A*((w+1:ℕ):ℝ)^v) (η+1/32)
    (by positivity) (by linarith only [hgap])
  refine ⟨K,hK,?_⟩
  filter_upwards [comparison_extra_placement_le hv.le η hη,
    (tendsto_add_atTop_nat v).eventually hbudget] with b hplacement hbudget
  let Cold := {J : Subgroup (Perm (Fin b)) // FourQuartetColdExterior (Nat.card U) J}
  let : Fintype Cold := Fintype.ofFinite _
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val V):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    let e : Cold ↪ Subgroup (Perm (Fin b)) := ⟨Subtype.val,Subtype.val_injective⟩
    have hall : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤
        Nat.card (Subgroup (Perm (Fin (b+v)))) := by
      have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
          Nat.card (Subgroup (Perm (Fin (b+v)))) := by
        have hm := orbitQuotientMap_tail_le b v 0 0 V
        rw [show b+(0+1)*v = b+v by omega] at hm
        simpa only [pow_zero,zero_le,ite_true,one_mul] using hm
      exact_mod_cast h
    calc
      _ = ∑ J ∈ (Finset.univ : Finset Cold).map e, (Nat.card (OrbitQuotientMap J V):ℝ) := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)).trans hall
  have htotal : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ)) ≤
      A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    calc
      _ ≤ ∑ J : Cold, A*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J.val V) :=
        Finset.sum_le_sum (fun J _ => hweight b J.val J.property)
      _ = A*(2:ℝ)^(η*b)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+w).descFactorial w:ℝ)*(A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+w))) // ∃ u, ∃ hu : InducesLocalAction H u U,
          FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
        ((b+w).descFactorial w:ℝ)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_over_le_sum b w U (FourQuartetColdExterior (Nat.card U))
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hn := subgroupCountBenchmark_pos (b+w)
  have hexp : (2:ℝ)^(-(((((w-v)/2:ℕ):ℝ)/4-(η+1/32))/2)*((b+v:ℕ):ℝ)) ≤
      (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (1/16:ℝ) ≤ (((((w-v)/2:ℕ):ℝ)/4-(η+1/32))/2) := by linarith only [hgap]
    have hb : (b:ℝ) ≤ ((b+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right b v
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (b+v)),hb,Nat.cast_nonneg (α := ℝ) b]
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark hn.le).trans
  calc
    _ = ((((b+w).descFactorial w:ℝ)*(2:ℝ)^(η*b))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+w) := by congr 1; ac_rfl
    _ ≤ ((((b+w).descFactorial (w-v):ℝ)*((w+1:ℕ):ℝ)^v*(2:ℝ)^((η+1/32)*((b+v:ℕ):ℝ)))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+w) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement hA) (by positivity)) hn.le
    _ = ((b+w).descFactorial (w-v):ℝ)*(A*((w+1:ℕ):ℝ)^v*(2:ℝ)^((η+1/32)*((b+v:ℕ):ℝ)))*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+w) := by congr 1; ac_rfl
    _ ≤ _ := by
      rw [show b+v+(w-v) = b+w by omega] at hbudget
      exact hbudget.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

/-- info: 'Erdos1162.binary_character_cold_marked_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_character_cold_marked_row

end Erdos1162
